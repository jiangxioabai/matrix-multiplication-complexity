import MatrixComplexityLean.RegularPartials
import Mathlib.Analysis.Calculus.MeanValue

/-! # Summing one-dimensional estimates over changed coordinates -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

variable [DecidableEq X] {f : Vec X → ℝ} {x y : Vec X} {δ ε : ℝ}

def mix (x y : Vec X) (s : Finset X) : Vec X := fun j => if j ∈ s then y j else x j

theorem one_axis (i : X) (s : Finset X) (hi : i ∉ s)
    (hδ : 0 < δ) (hε : 0 < ε) (hy : dist y x < δ)
    (h : ∀ z ∈ Metric.ball x δ, HasPartial f i z ∧ dist (coef f i z) (coef f i x) < ε) :
    |f (mix x y (insert i s)) - f (mix x y s) - coef f i x * (y i - x i)| ≤ ε * dist y x := by
  let a := mix x y s
  let z := Function.update a i
  let I := Metric.ball (x i) δ
  let g := fun t => axis f i a t - coef f i x * t
  let g' := fun t => coef f i (z t) - coef f i x
  have hmem (t : ℝ) (ht : t ∈ I) : z t ∈ Metric.ball x δ := by
    apply (dist_pi_lt_iff hδ).mpr
    intro j
    by_cases hj : j=i
    · subst j
      simpa [z] using (show dist t (x i) < δ from ht)
    simp only [z,Function.update_of_ne hj,a,mix]
    split
    · exact (dist_le_pi_dist y x j).trans_lt hy
    simpa
  have hg (t) (ht : t ∈ I) : HasDerivWithinAt g (g' t) I t := by
    have hh := (h (z t) (hmem t ht)).1
    have he : axis f i (z t) = axis f i a := by funext u; simp [z,axis]
    have hv : z t i = t := Function.update_self ..
    unfold HasPartial at hh
    rw [he,hv] at hh
    have hl := (hasDerivAt_id' t).const_mul (coef f i x)
    rw [mul_one] at hl
    exact (hh.sub hl).hasDerivWithinAt
  have hb (t) (ht : t ∈ I) : ‖g' t‖ ≤ ε := by
    rw [show g' t = coef f i (z t) - coef f i x from rfl,← dist_eq_norm]
    exact (h (z t) (hmem t ht)).2.le
  have hd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hb
    (convex_ball (x i) δ) (Metric.mem_ball_self hδ)
    (show y i ∈ I from (dist_le_pi_dist y x i).trans_lt hy)
  have hx : z (x i) = a := by
    have he : a i = x i := by simp [a,mix,hi]
    exact he ▸ Function.update_eq_self i a
  have hy' : z (y i) = mix x y (insert i s) := by
    funext j
    by_cases hj : j=i
    · subst j
      simp [z,mix]
    simp [z,Function.update_of_ne hj,a,mix,hj]
  have he : g (y i) - g (x i) =
      f (mix x y (insert i s)) - f (mix x y s) - coef f i x * (y i - x i) := by
    change (f (z (y i)) - _ ) - (f (z (x i)) - _) = _
    rw [hx,hy']
    unfold a
    ring
  rw [he,Real.norm_eq_abs,← dist_eq_norm] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist y x i) hε.le)

theorem several_axes (hδ : 0 < δ) (hε : 0 < ε) (hy : dist y x < δ)
    (h : ∀ z ∈ Metric.ball x δ, ∀ i, HasPartial f i z ∧ dist (coef f i z) (coef f i x) < ε)
    (s : Finset X) :
    |f (mix x y s) - f x - ∑ i ∈ s, coef f i x * (y i-x i)| ≤ (s.card:ℝ) * (ε * dist y x) := by
  induction s using Finset.induction_on with
  | empty => simp [(show mix x y ∅ = x by ext i; simp [mix])]
  | @insert i s hi ih =>
    have ha := one_axis i s hi hδ hε hy (fun z hz => h z hz i)
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      Finset.sum_insert hi]
    refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_le _ _).trans (add_le_add ih ha))
    ring

end MatrixComplexity.Tame.Regular
