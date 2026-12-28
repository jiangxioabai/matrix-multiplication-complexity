import MatrixComplexityLean.SeedFamily

/-! # The common error and the individual shifts in both scalar interpretations -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Simulation
open Family

variable {U : Type} {H : (U → ℝ) → K → Prop}
    {M N : A → ℕ} {σ : ℝ →+* K} {o : Alphabet K}
    (h : Simulation σ realOps o H)
    (S : Family A p d q M N)
    (u : XY p d q → ℝ) (μ : ℝ)
    {y : U → DiskVars A p d q → ℝ} {z : DiskVars A p d q → K}
    (hy : ∀ j, H (fun x => y x j) (z j))

include h hy


theorem move (i : A) (j : XY p d q) :
    H (fun x => point (RingHom.id ℝ) u μ (y x) i j) (point σ (σ ∘ u) μ z i j) :=
  h.add (h.const (u j)) (h.mul (h.const μ) (hy (.inr (i,j))))

theorem input (i : A) (j : XYZ p d q) :
    H (fun x => Family.input (RingHom.id ℝ) u μ (y x) i j)
      (Family.input σ (σ ∘ u) μ z i j) := by
  cases j with
  | inl j => exact h.move u μ hy i j
  | inr j =>
    exact h.add (h.sum Finset.univ fun l : Fin d =>
      h.mul (h.move u μ hy i (.inl (j.1,l))) (h.move u μ hy i (.inr (l,j.2)))) (hy (.inl j))

theorem tour (i : A) (j : DiskVars A p d q) (k : XYZ p d q) :
    H (fun x => Family.tour (RingHom.id ℝ) u μ (y x) i (basisV ℝ j) k)
      (Family.tour σ (σ ∘ u) μ z i (basisV K j) k) := by
  have hb (a : DiskVars A p d q) : H (fun _ => basisV ℝ j a) (basisV K j a) := by
    by_cases e : j=a
    · simpa [basisV,e] using h.const 1
    · simpa [basisV,e] using h.const 0
  have hs (a : XY p d q) := h.mul (h.const μ) (hb (.inr (i,a)))
  cases k with
  | inl k => exact h.add (hs k) (by change H (fun _ => 0) 0; simpa using h.const 0)
  | inr k =>
    exact h.add (h.sum Finset.univ fun l : Fin d =>
      h.add (h.mul (h.move u μ hy i (.inl (k.1,l))) (hs (.inr (l,k.2))))
        (h.mul (hs (.inl (k.1,l))) (h.move u μ hy i (.inr (l,k.2))))) (hb (.inl k))

theorem total :
    H (fun x => S.total (RingHom.id ℝ) realOps u μ (y x)) (S.total σ o (σ ∘ u) μ z) := by
  have h2 : H (fun _ => 2) (2:K) := by simpa [map_ofNat] using h.const 2
  have he (i : A) := h.res (S i) (h.input u μ hy i)
  exact h.sum Finset.univ fun i => h.div (h.sum Finset.univ fun j =>
    h.mul (he i j) (he i j)) h2

theorem field (j : DiskVars A p d q) :
    H (fun x => S.field (RingHom.id ℝ) realOps u μ (y x) j)
      (S.field σ o (σ ∘ u) μ z j) := by
  have he (i : A) := h.force (S i) (h.input u μ hy i)
  exact h.sum Finset.univ fun i => h.sum Finset.univ fun k =>
    h.mul (he i k) (h.tour u μ hy i j k)

end Simulation

end MatrixComplexity.LimitedRandomness
