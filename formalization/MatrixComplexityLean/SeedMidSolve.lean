import MatrixComplexityLean.SeedStratum
import MatrixComplexityLean.SeedRadius

/-! # Solving a moving linear equation by a disk crossing -/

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

open Link

theorem fixed_small (top : NoRetraction) {R : ℝ} (hR : 0 < R) {f : (I → ℝ) → I → ℝ}
    (hf : ContinuousOn f (disk I R)) (hb : ∀ x ∈ disk I R, dp (f x) (f x) ≤ R/2) :
    ∃ x ∈ disk I R, x = f x := by
  let a := fun x : I → ℝ => min 1 (2*(R-dp x x)/R)
  have ha : Continuous a := by unfold a dp; fun_prop
  have he : EqOn (fun x => x - a x • f x) id (rim I R) := by
    intro x hx
    have : dp x x = R := hx
    simp [a,this]
  obtain ⟨x,hx,h⟩ := crossing top hR
    (continuousOn_id.sub (ha.continuousOn.smul hf)) he
  have h0 : 0 ≤ a x := le_min zero_le_one
    (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) hR.le)
  have h1 : a x ≤ 1 := min_le_left _ _
  have he' : x = a x • f x := sub_eq_zero.mp h
  have hd : dp x x ≤ R/2 := by
    rw [he',dp_scale,dp_scalar]
    exact (mul_le_of_le_one_left (mul_nonneg h0 (pos _)) h1).trans
      ((mul_le_of_le_one_left (pos _) h1).trans (hb x hx))
  have ha' : a x = 1 := min_eq_left ((le_div_iff₀ hR).mpr (by linarith))
  exact ⟨x,hx,by simpa only [ha',one_smul] using he'⟩

theorem small_fixed (top : NoRetraction) (G : (I → ℝ) → MapV ℝ J I)
    {P : (I → ℝ) → Prop} (hc : ∀ᶠ x in 𝓝 0, P x ∧
      ∀ y, ContinuousAt (fun r : (I → ℝ) × (J → ℝ) => G r.1 r.2) (x,y)) :
    ∀ᶠ y in 𝓝 (0 : J → ℝ), ∃ x, P x ∧ x = G x y := by
  obtain ⟨R,hR,_,hr⟩ := small_disk hc
  let f := fun y : (I → ℝ) × (J → ℝ) => G y.1 y.2
  let U := {y | dp (f y) (f y) ≤ R/2}
  have hu : disk I R ×ˢ {(0:J → ℝ)} ⊆ interior U := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [Set.mem_singleton_iff] at hy
    change y = 0 at hy
    subst y
    have he := (show Continuous (fun x : I → ℝ => dp x x) by unfold dp; fun_prop).continuousAt.comp
      ((hr x hx).2 0)
    exact mem_interior_iff_mem_nhds.mpr (he.eventually (ge_mem_nhds (by
      simp only [Function.comp_apply,map_zero,dp_nil]; positivity)))
  obtain ⟨V,W,_,hW,hV,hw,hvw⟩ := generalized_tube_lemma (compact I R)
    isCompact_singleton isOpen_interior hu
  filter_upwards [hW.mem_nhds (hw (Set.mem_singleton _))] with y hy
  have hg : ContinuousOn (fun x => G x y) (disk I R) := fun x hx =>
    (((hr x hx).2 y).comp (x:=x) (f:=fun x => (x,y)) (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
  obtain ⟨x,hx,h⟩ := fixed_small top hR hg (fun x hx => show (x,y) ∈ U from interior_subset
    (hvw (show (x,y) ∈ V ×ˢ W from ⟨hV hx,hy⟩)))
  exact ⟨x,(hr x hx).1,h⟩

end Geometry

end MatrixComplexity.LimitedRandomness
