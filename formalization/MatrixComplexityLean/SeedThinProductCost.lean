import MatrixComplexityLean.SeedThinDataCost

/-! # Two concatenated products and their scalar contraction -/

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

include hc hz h₁ h₂
theorem actual_cost (h : Fast ρ v u (a*d) m n) :
    Can ρ P (m+m+v*(a*d)) (n+n+v*(a*d)*2) {fun x => actual L M (Z x) f g w} := by
  let X (k : Fin v) (i : Fin u) (x) := XL L M (Z x) f i k
  let Y (k : Fin v) (j : Fin u) (x) := YR L M (Z x) g k j
  let R : Fin (a*d) → Fin a × Fin d := finProdFinEquiv.symm
  let A (i : Fin u) (s : Fin (a*d)) (x) := lhs (Z x) (L ((R s).1,i)) (R s).2
  let B (j : Fin u) (s : Fin (a*d)) (x) := weightedB L (Z x) w (R s).1 (R s).2 j
  have ha := h _ hc X A (fun k i => h₁ (Or.inl ⟨(i,k),rfl⟩))
    (fun i s => hz ⟨.inl (.inl _),rfl⟩)
  have hb := h _ hc Y B (fun k j => h₁ (Or.inr ⟨(k,j),rfl⟩))
    (fun j s => h₂ (Or.inr ⟨((R s).1,(R s).2,j),rfl⟩))
  have he : (fun x => actual L M (Z x) f g w) =
      (fun x => ∑ z, packedDot (XA L M (Z x) f) z * packedDot (YB L M (Z x) g w) z) :=
    funext fun _ => (packed_dot _ _).symm
  rw [he]
  apply (ha.pair hb).after
  rw [← show size (Fin v × Fin (a*d)) = v*(a*d) by simp [size]]
  exact Can.dot (hc.more subset_union_left)
    (fun z x => packedDot (XA L M (Z x) f) z) (fun z x => packedDot (YB L M (Z x) g w) z)
    (fun z => Or.inr (Or.inl ⟨z,rfl⟩)) (fun z => Or.inr (Or.inr ⟨z,rfl⟩))

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
