import MatrixComplexityLean.SeedOrigin

/-! # Rows and columns outside the chosen minor -/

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

variable (L : MapV ℝ (XYZ p d q) I) (u : XY p d q → ℝ)
    (E : MapV ℝ (Fin 2) (Fin p)) (F : MapV ℝ (Fin 2) (Fin q))

def edgeL (x : Fin p → ℝ) : MapV ℝ I (Fin 2) where
  toFun w := adj F (adj (mv (adj (window L) w)) x)
  map_add' v w := by simp [mv_add,adj_add]
  map_smul' c w := by simp [mv_smul,adj_smul]

def edgeR (y : Fin q → ℝ) : MapV ℝ I (Fin 2) where
  toFun w := adj E (mv (adj (window L) w) y)
  map_add' v w := by simp [mv_add]
  map_smul' c w := by simp [mv_smul]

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

theorem Origin.base_rep (o : Origin L u E F v) (w : I → ℝ) :
    pull L u w = changeAt
      (together (fun k => E (R₁ w k)) (fun k => F (P₁ w k))) (M₁ v) := by
  have hm : M₁ v ∈ normals L u := ⟨v,o.baseZero,rfl⟩
  have ht := o.tight.self_of_nhds
  apply ht.unique ⟨w,rfl⟩ (ht.image hm _)
  · funext k
    change P₁ w k = adj E (pieceL k _)
    rw [hessL,togetherR]
    exact (LinearMap.congr_fun o.baseId _).symm
  funext k
  change R₁ w k = adj F (pieceR k _)
  rw [hessR,togetherL,block2_adj,show block2 E F (M₁ v)=LinearMap.id from o.baseId,adj_id]
  rfl

theorem Origin.left_proj (o : Origin L u E F v) (w : I → ℝ) (k : Fin d)
    (x : Fin p → ℝ) (hx : X₁ x v=0) : dp (pieceL k (pull L u w)) x=0 := by
  rw [o.base_rep,hessL,togetherR,adj_spec,adj_spec]
  change dp _ (X₁ x v)=_
  rw [hx,dp_nil]

theorem Origin.right_proj (o : Origin L u E F v) (w : I → ℝ) (k : Fin d)
    (y : Fin q → ℝ) (hy : Y₁ y v=0) : dp (pieceR k (pull L u w)) y=0 := by
  rw [o.base_rep,hessR,togetherL,adj_spec,adj_adj,adj_spec]
  change dp _ (Y₁ y v)=_
  rw [hy,dp_nil]

theorem Origin.zero_corner (o : Origin L u E F v) (hd : 0 < d)
    (x : Fin p → ℝ) (hx : X₁ x v=0) (y : Fin q → ℝ) :
    dp x (mv (M₁ v) y)=0 := by
  have hm : M₁ v ∈ normals L u := ⟨v,o.baseZero,rfl⟩
  have hh : det (block2 E F (M₁ v)) ≠ 0 := by
    change det (H₁ v) ≠ 0
    rw [o.baseId]; simp [det]
  rw [o.tight.self_of_nhds.factor_dp hd hm hh]
  exact (congrArg (fun z => dp z _) hx).trans (nil_dp _)

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
