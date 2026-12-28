import MatrixComplexityLean.SeedThinGram

/-! # Blockwise application of a real bilinear decomposition -/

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

def blend (h : Fin r → ℝ) (f : Fin r → X → ℝ) (i : X) := ∑ j, h j * f j i

def XL (f : Fin a × Fin b → ℝ) (i : Fin u) (k : Fin v) :=
  ∑ t : Fin a × Fin b, f t * lhs x (L (t.1,i)) (M (t.2,k))
def YR (g : Fin b × Fin a → ℝ) (k : Fin v) (j : Fin u) :=
  ∑ t : Fin b × Fin a, g t * rhs x (M (t.1,k)) (L (t.2,j))

def XYprod (f : Fin a × Fin b → ℝ) (g : Fin b × Fin a → ℝ) (z : Zed u u) :=
  ∑ k, XL L M x f z.1 k * YR L M x g k z.2

theorem term_sum (i j : Fin a) (z : Zed u u) :
    ∑ t, C.output t (i,j) * XYprod L M x (C.left t) (C.right t) z =
      part L (mul x) i j z := by
  change _ = ∑ k : Fin d, lhs x (L (i,z.1)) k * rhs x k (L (j,z.2))
  rw [← M.sum_comp,Fintype.sum_prod_type]
  simp only [XYprod,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  let f (w : Fin a × Fin b) := lhs x (L (w.1,z.1)) (M (w.2,k))
  let g (w : Fin b × Fin a) := rhs x (M (w.1,k)) (L (w.2,z.2))
  exact (C.combineBlocks_eq_tensor_sum (LinearMap.mul ℝ ℝ) f g (i,j)).trans
    (rectangular_tensor_sum (LinearMap.mul ℝ ℝ) f g (i,j))

def contraction (f : Fin a × Fin b → ℝ) (g : Fin b × Fin a → ℝ)
    (w : Zed a a → ℝ) :=
  ∑ i, ∑ j, ∑ z, w (i,j) * part L (errorOf x) i j z * XYprod L M x f g z

def innerTest := contraction L M x (blend h C.left) (blend h C.right) (blend h C.output)

theorem inner_correct (hx : Correct x) : innerTest L M x C h = 0 := by
  simp [innerTest,contraction,part,(error_zero _).mp hx]

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
