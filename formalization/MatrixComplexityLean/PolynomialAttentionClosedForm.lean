import MatrixComplexityLean.PolynomialAttentionLower
import MatrixComplexityLean.EqualOuterRankScaling

/-!
# Substituting the conditional rectangular exponent formula

Hypothesis 2.3 remains a hypothesis. Only its normalized equal-outer
instances are used. Sorting the three weights gives (1,1,t) for t ≤ 1
and (t,1,1) for t > 1.
-/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention

open AsymptoticCosts DeltaRule Filter

def sortedFormula (x y z : ℝ) := x+y + max ((x+y)*z-x*y) 0 ^ 2 / (4*x*y*z)

def Hypothesis23 : Prop := ∀ t : ℝ, 0 < t → rankOmega 1 t 1 =
  if t ≤ 1 then sortedFormula 1 1 t else sortedFormula t 1 1

variable {a b : ℝ} {σ k : ℕ}

theorem lower_rank_formula (k : ℕ) (ha : 0 < a) :
    lower k a = tau k a + rankOmega a (1-tau k a) a := by
  rw [rankOmega_equalOuter ha (by linarith [show tau k a ≤ 1-a from min_le_right _ _])]
  rfl

theorem upper_rank_formula (hσ : 0 < σ) (ha : 0 < a) :
    upper σ a = min (rankOmega 1 a 1) (rankOmega 1 ((σ:ℝ)*a) ((σ:ℝ)*a)) := by
  rw [rankOmega_unitOuter ha.le, rankOmega_longFirst (by positivity)]
  rfl

theorem middle_greater (H : Hypothesis23) (h : 1 ≤ b) :
    rectangularRankExponent b = b+1+1/(4*b) := by
  have hb := zero_lt_one.trans_le h
  rw [← rankOmega_unitOuter hb.le, H b hb]
  split
  · have hb1 : b = 1 := by linarith
    subst b
    norm_num [sortedFormula]
  · unfold sortedFormula
    rw [show (b+1)*1-b*1=1 by ring, max_eq_left (by norm_num)]
    ring

theorem middle_smaller (H : Hypothesis23) (ha : 0 < a) (ha' : a ≤ 1) :
    rectangularRankExponent a = 2+max (2*a-1) 0 ^2/(4*a) := by
  rw [← rankOmega_unitOuter ha.le, H a ha, if_pos ha']
  norm_num [sortedFormula]

theorem middle_half (H : Hypothesis23) (ha : 0 < a) (ha' : a ≤ 1/2) :
    rectangularRankExponent a = 2 := by
  rw [middle_smaller H ha (by linarith), max_eq_right (by linarith)]
  ring

theorem middle_over_half (H : Hypothesis23) (ha : 1/2 ≤ a) (ha' : a ≤ 1) :
    rectangularRankExponent a = 1+a+1/(4*a) := by
  have hp : 0 < a := by linarith
  rw [middle_smaller H hp ha', max_eq_left (by linarith)]
  field_simp
  ring

theorem short_formula (H : Hypothesis23) (ha : 0 < a) (ha' : a ≤ 1) :
    poweredOuterRankExponent a = 1+a+a^2/4 := by
  rw [poweredOuterRankExponent_eq ha ⟨_, rectangularRankAdmissible_entrywise (one_div_pos.mpr ha).le⟩,
    middle_greater H ((one_le_div ha).mpr ha')]
  field_simp


theorem aspect_numerator (k : ℕ) (a : ℝ) :
    1-tau k a = max (1-(k:ℝ)*a) a := by
  unfold tau
  rcases le_total ((k:ℝ)*a) (1-a) with h|h
  · rw [min_eq_left h, max_eq_left (by linarith)]
  · rw [min_eq_right h, max_eq_right (by linarith)]
    ring

/-- Equation (4), valid also in the quadratic and square cases. -/
theorem lower_explicit (H : Hypothesis23) (k : ℕ) (ha : 0 < a) :
    lower k a = 1+a+a^2/(4*max (1-(k:ℝ)*a) a) := by
  have hp : 0 < 1-tau k a := by rw [aspect_numerator]; exact lt_max_of_lt_right ha
  rw [lower, middle_greater H (aspect_ge k ha), aspect, ← aspect_numerator]
  field_simp
  ring

theorem quadratic_formula (H : Hypothesis23) (ha : 0 < a) (ha' : a ≤ 1) :
    gamma 2 a = 1+a+a^2/4 :=
  (quadratic_exact ha ha').2.2.trans (short_formula H ha ha')

theorem higher_strict (H : Hypothesis23) (hk : 0 < k) (ha : 0 < a) (ha' : a < 1) :
    gamma 2 a < lower k a := by
  have hmax : max (1-(k:ℝ)*a) a < 1 := max_lt (sub_lt_self _ (by positivity)) ha'
  have hp : 0 < max (1-(k:ℝ)*a) a := lt_max_of_lt_right ha
  rw [lower_explicit H k ha, quadratic_formula H ha ha'.le]
  exact add_lt_add_right (div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)) _

theorem smaller_than_full (H : Hypothesis23) (ha : 0 < a) (ha' : a < 1) :
    1+5*a/4 < rectangularRankExponent a := by
  rcases le_total a (1/2) with h|h
  · rw [middle_half H ha h]; linarith
  · rw [middle_over_half H h ha'.le]
    have hh : a/4 < 1/(4*a) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith

theorem quadratic_smaller (H : Hypothesis23) (ha : 0 < a) (ha' : a < 1) :
    gamma 2 a < rectangularRankExponent a := by
  rw [quadratic_formula H ha ha'.le]
  refine lt_trans ?_ (smaller_than_full H ha ha')
  nlinarith

/-- Appendix B.1. The two proved higher-degree bounds leave a gap
throughout the interior of the width interval. -/
theorem bounds_separate (H : Hypothesis23) (hσ : 2 ≤ σ) (ha : 0 < a) (ha' : a < 1) :
    lower (2*σ-2) a < upper σ a := by
  have hl : lower (2*σ-2) a ≤ 1+5*a/4 := by
    rw [lower_explicit H _ ha]
    have ht : a^2/(4*max (1-((2*σ-2:ℕ):ℝ)*a) a) ≤ a^2/(4*a) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    rw [show a^2/(4*a)=a/4 by field_simp] at ht
    linarith
  apply lt_min (hl.trans_lt (smaller_than_full H ha ha'))
  have hs : (2:ℝ) ≤ σ := by exact_mod_cast hσ
  apply lt_of_lt_of_le _ (one_add_le_poweredOuterRankExponent (by positivity))
  nlinarith

end MatrixComplexity.ExactPolynomialAttention
