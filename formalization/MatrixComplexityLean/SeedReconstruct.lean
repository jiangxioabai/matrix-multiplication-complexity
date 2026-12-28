import MatrixComplexityLean.SeedOffBlock

/-! # Reconstruction after removing the two leading directions on each side -/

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

theorem edge_left_sub (x : Fin p → ℝ) (a : V2) (w) :
    X₁ (x-E a) w = X₁ x w - adj (H₁ w) a := by
  change adj F (adj (mv (M₁ w)) (x-E a)) = _
  rw [map_sub,map_sub,block2_adj]
  rfl

theorem edge_right_sub (y : Fin q → ℝ) (a : V2) (w) :
    Y₁ (y-F a) w = Y₁ y w - H₁ w a := by
  change adj E (mv (M₁ w) (y-F a)) = _
  rw [map_sub,map_sub]
  rfl

theorem Origin.kill (o : Origin L u E F v) (hd : 0 < d) (w) (hw : H₁ w=0)
    (hl : ∀ x, X₁ x v=0 → X₁ x w=0) (hr : ∀ y, Y₁ y v=0 → Y₁ y w=0) :
    M₁ w=0 := by
  have hh (y : Fin q → ℝ) : Y₁ y w=0 := by
    have hy : Y₁ (y-F (Y₁ y v)) v=0 := by rw [edge_right_sub,o.baseId]; simp
    have he := hr _ hy
    rwa [edge_right_sub,hw,LinearMap.zero_apply,sub_zero] at he
  have h0 (x y) (hx : X₁ x v=0) : dp x (mv (M₁ w) y)=0 := by
    have hy : Y₁ (y-F (Y₁ y v)) v=0 := by rw [edge_right_sub,o.baseId]; simp
    have he := (o.outer hd x hx _ hy w).1
    have hf : dp x (mv (M₁ w) (F (Y₁ y v)))=0 := by
      rw [dp_comm,adj_spec,adj_spec]
      change dp _ (X₁ x w)=0
      rw [hl _ hx,dp_nil]
    rwa [map_sub,dp_diff,hf,sub_zero] at he
  have hz (x y) : dp x (mv (M₁ w) y)=0 := by
    have hx : X₁ (x-E (X₁ x v)) v=0 := by rw [edge_left_sub,o.baseId,adj_id]; simp
    have he := h0 _ y hx
    rw [dp_sub,adj_spec] at he
    change dp x (mv (M₁ w) y) - dp _ (Y₁ y w) = 0 at he
    rwa [hh,dp_nil,sub_zero] at he
  funext j
  obtain ⟨i,j⟩ := j
  have he := hz (basisV ℝ i) (basisV ℝ j)
  rw [basis_dp,mv_basis] at he
  exact he

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
