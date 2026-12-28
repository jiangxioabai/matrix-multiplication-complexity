import MatrixComplexityLean.SeedSliceFrame

/-! # Defining the gradient and potential uniformly over germs -/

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

namespace Slice
open Link
local notation "ι" => RingHom.id ℝ
variable (B : J → Zed p q → ℝ) (S : Straight ℝ (XYZ p d q) A m)

def point (B : J → Zed p q → ℝ) (σ : ℝ →+* K) (u : XY p d q → K) (z : J⊕Empty → K) :=
  translate u (action B σ z)

def cost (σ : ℝ →+* K) (o : Alphabet K) (u : XY p d q → K) (z : J⊕Empty → K) :=
  halfSquare (S.res σ o (point B σ u z))

def force (σ : ℝ →+* K) (o : Alphabet K) (u : XY p d q → K) (z : J⊕Empty → K) :=
  Sum.elim (pull B σ (right (S.force σ o (point B σ u z)))) (0 : Empty → K)

variable {U : Type} {H : (U → ℝ) → K → Prop}
    {σ : ℝ →+* K} {o : Alphabet K}
    (h : Simulation σ realOps o H)
    (u : XY p d q → ℝ)
    {y : U → J⊕Empty → ℝ} {z : J⊕Empty → K}
    (hy : ∀ j, H (fun x => y x j) (z j))

include h hy

theorem point_sim (j : XYZ p d q) :
    H (fun x => point B ι u (y x) j) (point B σ (σ ∘ u) z j) := by
  cases j with
  | inl i => exact h.const _
  | inr i =>
    exact h.add (h.sum Finset.univ fun k : Fin d =>
      h.mul (h.const (u (.inl (i.1,k)))) (h.const (u (.inr (k,i.2)))))
      (h.sum Finset.univ fun j => h.mul (h.const (B j i)) (hy (.inl j)))

theorem cost_sim :
    H (fun x => cost B S ι realOps u (y x)) (cost B S σ o (σ ∘ u) z) := by
  have h2 : H (fun _ => 2) (2:K) := by simpa [map_ofNat] using h.const 2
  have he := h.res S (point_sim B h u hy)
  exact h.div (h.sum Finset.univ fun j => h.mul (he j) (he j)) h2

theorem force_sim (j : J⊕Empty) :
    H (fun x => force B S ι realOps u (y x) j) (force B S σ o (σ ∘ u) z j) := by
  have he := h.force S (point_sim B h u hy)
  cases j with
  | inl j => exact h.sum Finset.univ fun i => h.mul (he (.inr i)) (h.const (B j i))
  | inr j => cases j

end Slice

end MatrixComplexity.LimitedRandomness
