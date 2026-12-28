import MatrixComplexityLean.SeedThinSelect

/-! # Summing disjoint blocks and evaluating the true norm via two Gram matrices -/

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
variable (L : Layout p a r) (x : Triple p d) (f g : Fin a → ℝ)

theorem norm_sum (c : Zed p p → ℝ) :
    dp c c = ∑ i, ∑ j, dp (part L c i j) (part L c i j) := by
  simp only [dp,Zed,Fintype.sum_prod_type,part]
  rw [← L.sum_comp]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin a))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← L.sum_comp]
  simp only [Fintype.sum_prod_type]

theorem all_norm (h : ∀ i j, dp (part L (claim x) i j) (part L (claim x) i j) =
    dp (part L (mul x) i j) (part L (mul x) i j)) : dp (claim x) (claim x) = dp (mul x) (mul x) := by
  rw [norm_sum L,norm_sum L (mul x)]
  simp_rw [h]

def gramL (z : Zed d d) := ∑ i, lhs x i z.1 * lhs x i z.2
def gramR (z : Zed d d) := ∑ j, rhs x z.1 j * rhs x z.2 j

theorem gram : dp (mul x) (mul x) = dp (gramL x) (gramR x) := by
  simp only [dp,Zed,Fintype.sum_prod_type,mul_eq,gramL,gramR]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  calc
    _ = ∑ z : Fin p × Fin p, ∑ y : Fin d × Fin d,
        (lhs x z.1 y.1 * rhs x y.1 z.2) * (lhs x z.1 y.2 * rhs x y.2 z.2) := by
          simp only [Fintype.sum_prod_type]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Fintype.sum_prod_type]
      repeat' (apply Finset.sum_congr rfl; intro _ _)
      ring

theorem norm_correct (h : Correct x) : normTest x = 0 := by
  rw [normTest,show claim x = mul x from h,sub_self]

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
