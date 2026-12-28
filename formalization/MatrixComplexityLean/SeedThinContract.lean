import MatrixComplexityLean.SeedThinTerm

/-! # Reassociating the candidate and product contractions in equation (37) -/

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

def weightedC (z : Zed u u) := ∑ t, w t * part L (claim x) t.1 t.2 z

def weightedB (i : Fin a) (k : Fin d) (j : Fin u) :=
  ∑ l, w (i,l) * rhs x k (L (l,j))

def candidate := dp (weightedC L x w) (XYprod L M x f g)

theorem candidate_sum : candidate L M x f g w =
    ∑ i, ∑ j, ∑ z, w (i,j) * part L (claim x) i j z * XYprod L M x f g z := by
  simp only [candidate,dp,weightedC,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Zed,Fintype.sum_prod_type]

def XA (t : Fin v) (i : Fin a) (k : Fin d) :=
  ∑ j, XL L M x f j t * lhs x (L (i,j)) k
def YB (t : Fin v) (i : Fin a) (k : Fin d) :=
  ∑ j, YR L M x g t j * weightedB L x w i k j

def actual :=
  ∑ t : Fin v, ∑ i : Fin a, ∑ k : Fin d,
    XA L M x f t i k * YB L M x g w t i k

def tile (i j : Fin a) (z : Zed u u) (t : Fin v) (k : Fin d) :=
  w (i,j)*lhs x (L (i,z.1)) k*rhs x k (L (j,z.2))*
    XL L M x f z.1 t * YR L M x g t z.2

theorem tile_sum (i : Fin a) (t : Fin v) (k : Fin d) :
    XA L M x f t i k * YB L M x g w t i k =
      ∑ j, ∑ z, tile L M x f g w i j z t k := by
  simp only [XA,YB,weightedB,Finset.sum_mul]
  simp only [Finset.mul_sum,tile,Zed,Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  ring

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
