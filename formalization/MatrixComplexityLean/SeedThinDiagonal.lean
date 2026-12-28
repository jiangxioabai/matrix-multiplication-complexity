import MatrixComplexityLean.SeedThinTerm

/-! # Recovering orthogonality by summing over the rank labels -/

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
open DeltaRule.RectangularRankPowerProgram
variable (L : Layout p a u) (M : Layout d b v) (x : Triple p d)
  (C : RectangularDecomposition a b a r) (h : Fin r → ℝ)

theorem dot_parts (c c' : Zed p p → ℝ) :
    dp c c' = ∑ i, ∑ j, dp (part L c i j) (part L c' i j) := by
  simp only [dp,Zed,Fintype.sum_prod_type,part]
  rw [← L.sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin a))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← L.sum_comp]
  simp only [Fintype.sum_prod_type]


theorem sum_terms :
    ∑ t, contraction L M x (C.left t) (C.right t) (C.output t) = dp (errorOf x) (mul x) := by
  rw [dot_parts L]
  unfold contraction
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← term_sum L M x C i j z,Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

variable {h}
theorem select_term {t : Fin r} (ht : Single h t) :
    innerTest L M x C h = (h t)^3 * contraction L M x (C.left t) (C.right t) (C.output t) := by
  have hb {X : Type} (f : Fin r → X → ℝ) (i : X) : blend h f i = h t * f t i :=
    ht.sum (fun a => f a i)
  have hx (i k) : XL L M x (blend h C.left) i k = h t * XL L M x (C.left t) i k := by
    simp only [XL,hb,Finset.mul_sum,mul_assoc]
  have hy (k j) : YR L M x (blend h C.right) k j = h t * YR L M x (C.right t) k j := by
    simp only [YR,hb,Finset.mul_sum,mul_assoc]
  simp only [innerTest,contraction,XYprod,hb,hx,hy,Finset.mul_sum]
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  ring

theorem orthogonal (hh : ∀ t, ∃ h, Single h t ∧ innerTest L M x C h=0) :
    dp (errorOf x) (mul x) = 0 := by
  rw [← sum_terms L M x C]
  apply Finset.sum_eq_zero
  intro t _
  obtain ⟨h,ht,he⟩ := hh t
  rw [select_term L M x C ht] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ht.1)

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
