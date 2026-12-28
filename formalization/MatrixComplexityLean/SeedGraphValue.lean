import MatrixComplexityLean.SeedInvertNormal

/-! # The quadratic remainder of the graph gives the dual product value -/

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

namespace Geometry

namespace Double

theorem product_mv (x : XY p d q → ℝ) (M : Zed p q → ℝ) :
    dp (prodVal x) M = ∑ k, dp (pieceL k x) (mv M (pieceR k x)) := by
  unfold dp
  simp only [prodVal,Finset.sum_mul,Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mval,dp,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  change x (.inl (i,k))*x (.inr (k,j))*M (i,j) =
    x (.inl (i,k))*(M (i,j)*x (.inr (k,j)))
  ring

variable (L : MapV ℝ (XYZ p d q) I) (u : XY p d q → ℝ)
    (E : MapV ℝ (Fin 2) (Fin p)) (F : MapV ℝ (Fin 2) (Fin q))

local notation "M₁" => adj (window L)
local notation "P₁" => rowsP L u E
local notation "R₁" => colsR L u F
local notation "H₁" => lead L E F
local notation "δ₁" => moveBy L u E F

theorem normal_value (x : XY p d q → ℝ) (w : I → ℝ) (h : pull L (u+x) w=0) :
    dp (L (graphPoint u)) w - dp (L (graphPoint (u+x))) w = dp (prodVal x) (M₁ w) := by
  have hg := variation L u x x 1
  rw [one_smul,one_smul] at hg
  have he : dp (slope L (u+x) x) w = 0 := by
    rw [adj_spec,show adj (slope L (u+x)) w=0 from h,dp_nil]
  have hp : prod2 x x = prodVal x + prodVal x := by
    funext i; simp [prod2,prodVal,Finset.sum_add_distrib]
  rw [hg,hp,map_add,dp_add,dp_add,adj_spec (window L)] at he
  rw [midpoint,variation,hp,map_add,dp_add,dp_add,dp_scale,dp_add,adj_spec (window L)]
  linear_combination -he

theorem move_value (w : I → ℝ) (h : pull L (u+δ₁ w) w=0) (hn : det (H₁ w) ≠ 0) :
    dp (L (graphPoint u)) w - dp (L (graphPoint (u+δ₁ w))) w =
      bil P₁ R₁ (solve (H₁ w)) w w := by
  rw [normal_value L u _ w h,product_mv,bil]
  apply Finset.sum_congr rfl; intro k _
  rw [moveBy,togetherL,togetherR,map_neg]
  have hh (x y : Fin p → ℝ) : dp (-x) (-y) = dp x y := by simp [dp]
  rw [hh,adj_spec E]
  change dp (adj (solve (H₁ w)) (R₁ w k)) (H₁ w (solve (H₁ w) (P₁ w k))) = _
  rw [solves hn,dp_comm,← adj_spec,dp_comm]

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
