import MatrixComplexityLean.SeedPatch

/-! # Joint recovery from regular accepting traces on a graph neighborhood -/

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

open Link
namespace Family

variable {M N : A → ℕ} (S : Family A p d q M N)
variable (σ : ℝ →+* K) (o : Alphabet K) (u : XY p d q → K) (μ : ℝ) (y : DiskVars A p d q → K)

/-- On a nonempty open set the frozen programs are regular, their
equalities hold on the graph, and their common output zero germ consists
only of the correct product. The isolating radius can vary with the input. -/
def Identifying := ∃ u, ∀ᶠ x in 𝓝 u, Patch S x

variable {S}
theorem Identifying.select (h : Identifying S)
    (hardy : HardyCoordinates realOps) (top : NoRetraction) (μ : ℝ) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (C : Finset ℝ)
      (x : XY p d q → ℝ) (w : Zed p q → ℝ)
      (b : Coordinates realOps K (XY p d q) (Zed p q) C x w)
      (z : DiskVars A p d q → K), Patch S x ∧ Solution b S μ z := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨U,hs,ho,hx⟩ := mem_nhds_iff.mp hu
  let C := insert μ S.vars
  obtain ⟨x,hx,w,_,G,instG,instC,⟨b⟩⟩ :=
    hardy C U (Set.univ : Set (Zed p q → ℝ)) ho ⟨u,hx⟩ isOpen_univ Set.univ_nonempty
  have hf : Patch S x := hs hx
  obtain ⟨R,hR,hr,hh⟩ := hf.link μ
  have hc : S.vars ⊆ insert R C := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  obtain ⟨z,hz⟩ := hh.pick (b.expand hr) hc (by simp [C]) top hR (by simp)
  exact ⟨G,instG,instC,_,x,w,b.expand hr,z,hf,hz⟩

/-- Theorem 6.1. Each trace receives a nonnegative integer count at most
pq and at most three times its nonlinear cost. For positive counts the
reduced-area projected product price is at most 72 times that cost. -/
theorem joint_recovery (hardy : HardyCoordinates realOps) (top : NoRetraction)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) (h : Identifying S) :
    ∃ a : A → ℕ, p*q ≤ ∑ i, a i ∧ ∀ i, Allocation p d q (a i) (M i) := by
  obtain ⟨G,instG,instC,C,x,w,b,z,hf,hz⟩ := h.select hardy top 1
  exact (hz.joint hd hf.accepts).allocate hp hd hq

end Family

end MatrixComplexity.LimitedRandomness
