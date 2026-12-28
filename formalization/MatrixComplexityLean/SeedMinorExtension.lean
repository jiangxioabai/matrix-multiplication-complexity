import MatrixComplexityLean.SeedCorner
import MatrixComplexityLean.SeedDirectional

/-! # Vanishing of all second minors after extending the scalar field -/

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

namespace Singular

open Geometry

variable {L : Lens ℝ K}

def minorSum (i a : Fin p) (j b : Fin q) (x y : Zed p q → K) :=
  x (i,j)*y (a,b) + y (i,j)*x (a,b) - x (i,b)*y (a,j) - y (i,b)*x (a,j)

theorem minorSum_symm (i a : Fin p) (j b : Fin q) (x y : Zed p q → K) :
    minorSum i a j b x y = minorSum i a j b y x := by unfold minorSum; ring

theorem minorSum_lin (L : Lens ℝ K) (z : I → K) (P : MapV ℝ I (Zed p q)) (x)
    (i a : Fin p) (j b : Fin q) :
    minorSum i a j b x (liftProj L P z) =
      ∑ k, z k * minorSum i a j b x (up L (P (basisV ℝ k))) := by
  simp only [liftProj,minorSum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem minor_proj [CharZero K] (L : Lens ℝ K) {W : SpaceV (Zed p q)}
    (h : ∀ w ∈ W, rankOne w) {P : MapV ℝ (Zed p q) (Zed p q)}
    (hp : ∀ z, P z ∈ W) (z : Zed p q → K) (i a : Fin p) (j b : Fin q) :
    liftProj L P z (i,j)*liftProj L P z (a,b) = liftProj L P z (i,b)*liftProj L P z (a,j) := by
  have hh {x y} (hx : x ∈ W) (hy : y ∈ W) :
      minorSum i a j b (up L x) (up L y) = 0 := by
    have he : minorSum i a j b x y=0 := by
      have hf := h _ (W.add_mem hx hy) i a j b
      simp only [Pi.add_apply] at hf
      unfold minorSum
      linear_combination hf - h _ hx i a j b - h _ hy i a j b
    simpa [minorSum,up] using congrArg L.lift he
  have he : minorSum i a j b (liftProj L P z) (liftProj L P z)=0 := by
    rw [minorSum_lin]
    apply Finset.sum_eq_zero; intro k _
    rw [minorSum_symm,minorSum_lin,Finset.sum_eq_zero,mul_zero]
    intro l _
    rw [hh (hp _) (hp _),mul_zero]
  unfold minorSum at he
  linear_combination he / 2

end Singular

end MatrixComplexity.LimitedRandomness
