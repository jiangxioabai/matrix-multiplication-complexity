import MatrixComplexityLean.SeedSweep
import MatrixComplexityLean.SeedUniform

/-! # Covering the exceptional inner dimension and the rank-one endpoint -/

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

theorem both_sides (M : MapV ℝ (X⊕Y) I) :
    linearSize M ≤ linearSize (M.comp (base (0 : MapV ℝ X Y))) +
      linearSize (M.comp (zz X ℝ Y)) := by
  let A := (base (0 : MapV ℝ X Y))
  let B := zz X ℝ Y
  rw [← rank_adj M,← rank_adj (M.comp A),← rank_adj (M.comp B)]
  apply le_trans _ (size_pair _ _)
  apply size_ker
  intro v hv
  have ha : adj (M.comp A) v = 0 := congrArg Prod.fst hv
  have hb : adj (M.comp B) v = 0 := congrArg Prod.snd hv
  apply ext_dp
  intro z
  have he : A (Link.left z) + B (Link.right z) = z := by
    funext i; cases i <;> simp [A,B,zz,base,merge,Link.left,Link.right]
  have h1 := adj_spec (M.comp A) (Link.left z) v
  have h2 := adj_spec (M.comp B) (Link.right z) v
  rw [ha,dp_nil,LinearMap.comp_apply] at h1
  rw [hb,dp_nil,LinearMap.comp_apply] at h2
  rw [dp_comm,← adj_spec,nil_dp]
  conv_lhs => rw [← he,map_add,dp_add,h1,h2,zero_add]

theorem area_three {W : SpaceV (Zed p q)} (h : width W ≤ 3) : widthOf W ≤ 2 := by
  apply (area W).trans
  unfold width at h
  generalize widthOf (cols W) = a at *
  generalize widthOf (rows W) = b at *
  have ha : a ≤ 3 := by omega
  interval_cases a <;> omega

open Straight
variable {T : Type} [Fintype T] (S : Straight ℝ (XYZ p d q) T m)
    (u : XY p d q → ℝ)
local notation "ι" => RingHom.id ℝ

def room (r : ℕ) := ∃ W, widthOf W ≤ r ∧ invisible S u W

theorem scalar_exception (h : ∀ᶠ x in 𝓝 u, holds S x)
    (hr : linearSize (pull (S.record ι) u) = 3)
    (ht : width (normals (S.record ι) u) = 2) : room S u 2 := by
  let L := S.record ι
  have hn : widthOf (normals L u) ≤ 1 := by
    apply (area _).trans
    change width (normals L u) = 2 at ht
    unfold width at ht
    generalize widthOf (cols (normals L u)) = a at *
    generalize widthOf (rows (normals L u)) = b at *
    have ha : a ≤ 2 := by omega
    interval_cases a <;> omega
  have hw : linearSize L ≤ 4 := by rw [← records_count L u,hr]; omega
  let A := base (0 : MapV ℝ (Fin p × Fin d) (Fin d × Fin q))
  let B := zz (Fin p × Fin d) ℝ (Fin d × Fin q)
  have ha (x) : prodVal (A x) = 0 := by ext; simp [prodVal,A,base,merge]
  have hb (x) : prodVal (B x) = 0 := by ext; simp [prodVal,B,zz,merge]
  obtain ⟨W,he,h1⟩ := sweep S u A ha h
  obtain ⟨H,hf,h2⟩ := sweep S u B hb h
  have hs := both_sides (slope L u)
  rw [pull,rank_adj] at hr
  by_cases hh : widthOf W ≤ 2
  · exact ⟨W,hh,he⟩
  exact ⟨H,by simp only [L,A,B] at *; omega,hf⟩

theorem rank_one_endpoint (top : Link.NoRetraction) {U : Set (XY p d q → ℝ)}
    (h : ∀ᶠ x in 𝓝 u, holds S x) (hs : Study (S.record ι) U u) : room S u 2 := by
  rcases hs.dichotomy with h1|⟨_,h2,h3⟩
  · refine ⟨_,area_three h1,?_⟩
    have he : ∀ᶠ v in 𝓝 u, ∀ e ∈ perp (total (S.record ι) U),
        ∀ w ∈ normals (S.record ι) v, dp e w = 0 := by
      filter_upwards [hs.stable.openSet.mem_nhds hs.mem] with v hv e he w hw
      exact he w (normal_total hv hw)
    filter_upwards [transport _ u top (hs.stable.flat _ hs.mem) he h] with e he h₀
    obtain ⟨v,hv,hL⟩ := he h₀
    exact (S.factors ι realOps hL).trans hv.2
  exact scalar_exception S u h h2 h3

end Geometry

end MatrixComplexity.LimitedRandomness
