import MatrixComplexityLean.SeedHidden

/-! # Rank accounting for projected spaces of conormals -/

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

theorem rank_joint (A : MapV ℝ I J) (B : MapV ℝ I X) :
    linearSize A + widthOf ((LinearMap.ker A).map B) =
      linearSize (A.prod B) := by
  let H := LinearMap.ker A
  let G := B.comp H.subtype
  have he : LinearMap.range G = H.map B := by unfold G; rw [LinearMap.range_comp,Submodule.range_subtype]
  have hk : (LinearMap.ker G).map H.subtype = LinearMap.ker (A.prod B) := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact Prod.ext v.property hv
    · intro hx
      have ht : A x=0 := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
      have hs : B x=0 := congrArg Prod.snd (LinearMap.mem_ker.mp hx)
      exact ⟨⟨x,ht⟩,hs,rfl⟩
  have hf := (Submodule.equivMapOfInjective H.subtype H.injective_subtype
    (LinearMap.ker G)).finrank_eq
  rw [hk] at hf
  have h1 := G.finrank_range_add_finrank_ker
  rw [he,hf] at h1
  have h2 := A.finrank_range_add_finrank_ker
  have h3 := (A.prod B).finrank_range_add_finrank_ker
  unfold linearSize widthOf
  unfold H at h1
  omega

theorem rank_forget (A : MapV ℝ I J) (B : MapV ℝ I X) (P : MapV ℝ I Y)
    (h : ∀ x, A x = 0 → P x = 0) :
    linearSize P + widthOf ((LinearMap.ker P).map B) ≤
      linearSize A + widthOf ((LinearMap.ker A).map B) := by
  rw [rank_joint,rank_joint]
  apply size_ker
  intro x hx
  have hy : B x = 0 := congrArg Prod.snd hx
  exact Prod.ext (h _ (congrArg Prod.fst hx)) hy

variable {U : Set (XY p d q → ℝ)}
variable {W H : SpaceV (Zed p q)} {S T : Finset (Fin d)} {k : Fin d}
  {u v : XY p d q → ℝ} {L : MapV ℝ (XYZ p d q) I}
variable {V : Set (XY p d q → ℝ)}


theorem records_count (L : MapV ℝ (XYZ p d q) I) (u : XY p d q → ℝ) :
    linearSize (pull L u) + widthOf (normals L u) = linearSize L := by
  rw [normals,rank_joint,← rank_adj L]
  have he (x : XY p d q → ℝ) (a : I → ℝ) :
      dp x (pull L u a) = dp (base (jacobian u) x) (adj L a) := by
    rw [pull,← adj_spec,← adj_spec]; rfl
  have hz (x : Zed p q → ℝ) (a : I → ℝ) :
      dp x (adj (window L) a) = dp (zz (XY p d q) ℝ (Zed p q) x) (adj L a) := by
    rw [← adj_spec,← adj_spec]; rfl
  apply le_antisymm
  · apply size_ker
    intro a ha
    refine Prod.ext (ext_dp fun x => ?_) (ext_dp fun y => ?_)
    · change dp (pull L u a) x = dp 0 x
      rw [dp_comm,he,ha,dp_nil,nil_dp]
    · change dp (adj (window L) a) y = dp 0 y
      rw [dp_comm,hz,ha,dp_nil,nil_dp]
  apply size_ker
  intro a ha
  have h1 : pull L u a = 0 := congrArg Prod.fst ha
  have h2 : adj (window L) a = 0 := congrArg Prod.snd ha
  apply ext_dp
  intro x
  let y := Link.left x
  let z := Link.right x - jacobian u y
  have hf : x = base (jacobian u) y + zz (XY p d q) ℝ (Zed p q) z := by
    funext i
    cases i with
    | inl i => exact (add_zero _).symm
    | inr i => exact (add_sub_cancel _ _).symm
  rw [dp_comm,hf,dp_add,← he,← hz,h1,h2,dp_nil,dp_nil,nil_dp,add_zero]

end Geometry

end MatrixComplexity.LimitedRandomness
