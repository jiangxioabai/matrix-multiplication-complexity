import MatrixComplexityLean.SeedThinContract

/-! # The low-rank contraction needs no copy of the true product -/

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
variable (L : Layout p a u) (M : Layout d b v) (x : Triple p d)
    (f : Fin a × Fin b → ℝ) (g : Fin b × Fin a → ℝ) (w : Zed a a → ℝ)

theorem actual_sum : actual L M x f g w =
    ∑ i, ∑ j, ∑ z, w (i,j)* part L (mul x) i j z * XYprod L M x f g z := by
  simp only [actual,tile_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ tk : Fin v × Fin d, ∑ jz : Fin a × Zed u u,
        tile L M x f g w i jz.1 jz.2 tk.1 tk.2 := by simp only [Fintype.sum_prod_type]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ => ?_
      simp only [part,mul_eq,XYprod,Finset.sum_mul,tile]
      simp only [Finset.mul_sum,Finset.sum_mul]
      repeat' (apply Finset.sum_congr rfl; intro _ _)
      ring

theorem regroup : contraction L M x f g w =
    candidate L M x f g w - actual L M x f g w := by
  rw [candidate_sum,actual_sum]
  simp only [contraction,part,errorOf,Pi.sub_apply,mul_sub,sub_mul,
    Finset.sum_sub_distrib,Thin.mul]

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
