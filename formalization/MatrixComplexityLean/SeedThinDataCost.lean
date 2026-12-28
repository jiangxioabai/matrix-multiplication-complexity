import MatrixComplexityLean.SeedThinForms

/-! # The compressed candidate contraction costs one product and an inner product -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Thin
open Construction
variable {ρ : Rules ℝ} {P : Bank ℝ I} {K : ℕ}
    (hc : Can.Constants P) (Z : (I → ℝ) → Triple p d) (hz : LineBank Z ⊆ P)
    (L : Layout p a u) (M : Layout d b v) {f : Fin a × Fin b → ℝ}
    {g : Fin b × Fin a → ℝ} {w : Zed a a → ℝ}
variable (h₁ : portXY L M Z f g ⊆ P) (h₂ : portCB L Z w ⊆ P)

include hc h₁ h₂
theorem data_cost (h : Fast ρ u v u m n) :
    Can ρ P (m+u*u) (n+u*u*2) {fun x => candidate L M (Z x) f g w} := by
  let X (i : Fin u) (k : Fin v) (x) := XL L M (Z x) f i k
  let Y (k : Fin v) (j : Fin u) (x) := YR L M (Z x) g k j
  have ha := h _ hc X Y (fun i k => h₁ (Or.inl ⟨(i,k),rfl⟩))
    (fun k j => h₁ (Or.inr ⟨(k,j),rfl⟩))
  apply ha.after
  have he : size (Zed u u) = u*u := by simp [size,Zed]
  rw [← he]
  exact Can.dot (hc.more subset_union_left) (fun z x => weightedC L (Z x) w z)
    (fun z x => XYprod L M (Z x) f g z)
    (fun z => Or.inl (h₂ (Or.inl ⟨z,rfl⟩))) (fun z => Or.inr ⟨z,rfl⟩)

def packedDot (r : Fin v → Fin a → Fin d → ℝ) (z : Fin v × Fin (a*d)) :=
  r z.1 (finProdFinEquiv.symm z.2).1 (finProdFinEquiv.symm z.2).2

omit hc h₁ h₂ in
theorem packed_dot (x y : Fin v → Fin a → Fin d → ℝ) :
    (∑ z, packedDot x z * packedDot y z) = ∑ t, ∑ i, ∑ k, x t i k * y t i k := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← (finProdFinEquiv (m:=a) (n:=d)).sum_comp]
  simp only [Fintype.sum_prod_type,packedDot,Equiv.symm_apply_apply]

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
