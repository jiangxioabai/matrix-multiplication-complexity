import MatrixComplexityLean.SeedDoublePivot
import MatrixComplexityLean.SeedTight

/-! # Recovering surrounding matrix entries from the leading block -/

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

variable {M : Zed p q → ℝ}

theorem Tight.column (h : Tight L u E F) (hd : 0 < d) (hm : M ∈ normals L u)
    (y : Fin q → ℝ) (he : adj E (mv M y)=0) : mv M y=0 := by
  let x : XY p d q → ℝ := together 0 (fun _ => y)
  have h1 : projL E (changeAt x M)=0 := by
    funext k
    change adj E (pieceL k (changeAt x M))=0
    rw [hessL]
    exact he
  have h2 : projR F (changeAt x M)=0 := by
    funext k
    change adj F (pieceR k (changeAt x M))=0
    simp [hessR,x]
  have hz := h.zero (h.image hm x) h1 h2
  have hv := congrArg (pieceL ⟨0,hd⟩) hz
  rw [hessL,map_zero] at hv
  exact hv

theorem Tight.factor (h : Tight L u E F) (hd : 0 < d) (hm : M ∈ normals L u)
    (hn : det (block2 E F M) ≠ 0) (y : Fin q → ℝ) :
    mv M y = mv M (F (solve (block2 E F M) (adj E (mv M y)))) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply h.column hd hm
  rw [map_sub,map_sub,sub_eq_zero]
  exact (solves hn _).symm

theorem Tight.factor_dp (h : Tight L u E F) (hd : 0 < d) (hm : M ∈ normals L u)
    (hn : det (block2 E F M) ≠ 0) (x : Fin p → ℝ) (y : Fin q → ℝ) :
    dp x (mv M y) = dp (adj F (adj (mv M) x)) (solve (block2 E F M) (adj E (mv M y))) := by
  conv_lhs => rw [h.factor hd hm hn y,dp_comm,adj_spec,adj_spec,dp_comm]

theorem adj_id : adj (LinearMap.id : End2) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext i
  exact basis_dp x i

theorem free_blocks (hr : ∀ᶠ x in 𝓝 u, linearSize (pull L x) ≤ linearSize (pull L u))
    (hm : M ∈ normals L u) (he : block2 E F M=LinearMap.id) :
    Indep (rowsP L u E) (colsR L u F) := by
  intro x y
  let z := together (fun k => E (y k)) (fun k => F (x k))
  obtain ⟨w,hw⟩ := normal_image L u hr hm z
  refine ⟨w,?_,?_⟩
  · funext k
    change adj E (pieceL k (pull L u w)) = _
    rw [show pull L u w = changeAt z M from hw,hessL]
    exact LinearMap.congr_fun he (x k)
  funext k
  change adj F (pieceR k (pull L u w)) = _
  rw [show pull L u w = changeAt z M from hw,hessR]
  simp [z,block2_adj,he,adj_id]

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
