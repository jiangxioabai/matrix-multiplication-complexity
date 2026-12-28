import MatrixComplexityLean.SeedBlockImage

/-! # Solving explicitly for a nearby graph point -/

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

def lead : (I → ℝ) →ₗ[ℝ] End2 where
  toFun w := block2 E F (adj (window L) w)
  map_add' v w := by rw [map_add,block2_add]
  map_smul' t w := by rw [map_smul,block2_smul]; rfl

local notation "M₁" => adj (window L)
local notation "P₁" => rowsP L u E
local notation "R₁" => colsR L u F
local notation "H₁" => lead L E F

def moveBy (w : I → ℝ) : XY p d q → ℝ :=
  together (fun k => -E (adj (solve (H₁ w)) (R₁ w k))) (fun k => -F (solve (H₁ w) (P₁ w k)))

local notation "δ₁" => moveBy L u E F

theorem move_normal (w : I → ℝ) (h : Tight L (u+δ₁ w) E F)
    (he : det (H₁ w) ≠ 0) : pull L (u+δ₁ w) w=0 := by
  apply h.zero ⟨w,rfl⟩
  · funext k
    change adj E (pieceL k (pull L (u+δ₁ w) w))=0
    rw [pull_change,map_add,map_add,hessL,moveBy,togetherR,map_neg,map_neg]
    change P₁ w k + -(H₁ w (solve (H₁ w) (P₁ w k))) = _
    rw [solves he,add_neg_cancel]
  funext k
  change adj F (pieceR k (pull L (u+δ₁ w) w))=0
  rw [pull_change,map_add,map_add,hessR,moveBy,togetherL,map_neg,map_neg,block2_adj]
  change R₁ w k + -(adj (H₁ w) (adj (solve (H₁ w)) (R₁ w k))) = _
  rw [adj_solves he,add_neg_cancel]

theorem move_left (w : I → ℝ) (h : pull L (u+δ₁ w) w=0) (k : Fin d) :
    pieceL k (pull L u w) = mv (M₁ w) (F (solve (H₁ w) (P₁ w k))) := by
  rw [pull_change] at h
  have hg := congrArg (pieceL k) h
  rwa [map_add,hessL,moveBy,togetherR,map_neg,← sub_eq_add_neg,map_zero,sub_eq_zero] at hg

theorem move_right (w : I → ℝ) (h : pull L (u+δ₁ w) w=0) (k : Fin d) :
    pieceR k (pull L u w) = adj (mv (M₁ w)) (E (adj (solve (H₁ w)) (R₁ w k))) := by
  rw [pull_change] at h
  have hg := congrArg (pieceR k) h
  rwa [map_add,hessR,moveBy,togetherL,map_neg,← sub_eq_add_neg,map_zero,sub_eq_zero] at hg

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
