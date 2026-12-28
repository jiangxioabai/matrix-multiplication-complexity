import MatrixComplexityLean.SeedEdges
import MatrixComplexityLean.SeedLineTest

/-! # Coefficient tests for all three off-block positions -/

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

variable {L : MapV ℝ (XYZ p d q) I} {u : XY p d q → ℝ}
    {E : MapV ℝ (Fin 2) (Fin p)} {F : MapV ℝ (Fin 2) (Fin q)}
variable {v : I → ℝ}
local notation "M₁" => adj (window L)
local notation "P₁" => rowsP L u E
local notation "R₁" => colsR L u F
local notation "H₁" => lead L E F
local notation "δ₁" => moveBy L u E F

local notation "X₁" => edgeL L F
local notation "Y₁" => edgeR L E

theorem Origin.outer (o : Origin L u E F v) (hd : 0 < d)
    (x : Fin p → ℝ) (hx : X₁ x v=0) (y : Fin q → ℝ) (hy : Y₁ y v=0) (w) :
    dp x (mv (M₁ w) y)=0 ∧ dp (X₁ x w) (Y₁ y w)=0 := by
  suffices hs : dp x (mv (M₁ w) y)=0 ∧ dp (X₁ x w) (Y₁ y w)=0 ∧
      dp (X₁ x w) (H₁ w (Y₁ y w))=0 from ⟨hs.1,hs.2.1⟩
  apply line_test
  filter_upwards [o.around w (D:=fun _ => True) (Eventually.of_forall fun _ => trivial)] with t ht
  obtain ⟨he,hne,hg,_⟩ := ht
  let z := v+t • w
  have hm : M₁ z ∈ normals L (u+δ₁ z) := ⟨z,hne,rfl⟩
  have hh : dp x (mv (M₁ z) y) = dp (X₁ x z) (solve (H₁ z) (Y₁ y z)) :=
    hg.factor_dp hd hm he x y
  change det (H₁ z) ≠ 0 at he
  simp only [z,map_add,map_smul,o.baseId] at he
  refine ⟨he,?_⟩
  simpa only [z,map_add,map_smul,hx,hy,mv_add,mv_smul,LinearMap.add_apply,LinearMap.smul_apply,
    dp_plus,dp_scalar,o.zero_corner hd x hx y,zero_add,o.baseId] using hh

theorem Origin.c_left (o : Origin L u E F v) (x : Fin p → ℝ) (hx : X₁ x v=0)
    (w) (k : Fin d) :
    dp (X₁ x w) (P₁ w k)=0 ∧ dp (X₁ x w) (H₁ w (P₁ w k))=0 := by
  apply (line_test _ _ _ 0 ?_).2
  filter_upwards [o.around w (D:=fun _ => True) (Eventually.of_forall fun _ => trivial)] with t ht
  obtain ⟨he,hne,_,_⟩ := ht
  let z := v+t • w
  have hh := o.left_proj z k x hx
  rw [move_left L u E F z hne k,adj_spec,adj_spec,dp_comm] at hh
  change dp (X₁ x z) (solve (H₁ z) (P₁ z k)) = 0 at hh
  refine ⟨by simpa only [map_add,map_smul,o.baseId] using he,?_⟩
  simpa only [z,map_add,map_smul,hx,o.zeroL,zero_add,o.baseId,mul_zero,Pi.smul_apply] using hh.symm

theorem Origin.c_right (o : Origin L u E F v) (y : Fin q → ℝ) (hy : Y₁ y v=0)
    (w) (k : Fin d) :
    dp (Y₁ y w) (R₁ w k)=0 ∧ dp (Y₁ y w) (adj (H₁ w) (R₁ w k))=0 := by
  rw [dp_comm _ (R₁ w k),← adj_spec,dp_comm _ (R₁ w k)]
  apply (line_test _ _ _ 0 ?_).2
  filter_upwards [o.around w (D:=fun _ => True) (Eventually.of_forall fun _ => trivial)] with t ht
  obtain ⟨he,hne,_,_⟩ := ht
  let z := v+t • w
  have hh := o.right_proj z k y hy
  rw [move_right L u E F z hne k,adj_spec,adj_adj,adj_spec,dp_comm,← adj_spec,dp_comm] at hh
  change dp (R₁ z k) (solve (H₁ z) (Y₁ y z)) = 0 at hh
  refine ⟨by simpa only [map_add,map_smul,o.baseId] using he,?_⟩
  simpa only [z,map_add,map_smul,hy,o.zeroR,zero_add,o.baseId,mul_zero,Pi.smul_apply] using hh.symm

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
