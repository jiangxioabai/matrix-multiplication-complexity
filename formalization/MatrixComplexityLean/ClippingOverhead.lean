import MatrixComplexityLean.ClippingSharpGrowth

/-! # Exact overhead and its strict separation regimes -/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping

open DeltaRule AsymptoticCosts Filter

variable {a b t x y : ℝ}

def ratioCost (a b t : ℝ) (N : ℕ) := fullCost a b t N / plainCost a b t N

def polynomialOverhead (a b t : ℝ) : Prop :=
  ∃ δ > (0:ℝ), ∀ᶠ N : ℕ in atTop, (N:ℝ)^δ ≤ ratioCost a b t N

theorem polynomial_iff {δ : ℝ} (h : PowerGrowth (ratioCost a b t) δ) :
    polynomialOverhead a b t ↔ 0 < δ := by
  constructor
  · rintro ⟨d,hd,hf⟩
    have hl : LowerBound (ratioCost a b t) d := by
      intro ε he
      filter_upwards [hf,eventually_ge_atTop 1] with n hn h1
      exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1 : (1:ℝ) ≤ n)
        (sub_le_self d he.le)).trans hn
    exact hd.trans_le (le_of_lowerBound_of_admissible hl h.upper)
  · intro hd
    exact ⟨δ-δ/2,by linarith,h.lower _ (half_pos hd)⟩

theorem overhead (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    PowerGrowth (ratioCost a b t) (max (S a b t-P a b t) 0) ∧
      (polynomialOverhead a b t ↔ P a b t < S a b t) := by
  obtain ⟨hp,_,hf,_⟩ := sharp_growth ha hb ht
  have hr : PowerGrowth (ratioCost a b t) (max (S a b t-P a b t) 0) := by
    rw [show max (S a b t-P a b t) 0 = max (P a b t) (S a b t) - P a b t by
      rw [← max_sub_sub_right,sub_self,max_comm]]
    exact hf.power.div hp.power
  exact ⟨hr,by simpa using polynomial_iff hr⟩

theorem free_boundary (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    ¬ polynomialOverhead 0 b t ∧ ¬ polynomialOverhead a b 0 := by
  rw [(overhead le_rfl hb ht).2,(overhead ha hb le_rfl).2,(zero_outer hb ht).1,(zero_outer hb ht).2]
  exact ⟨lt_irrefl _,not_lt_of_ge (zero_tokens ha hb).2⟩

/-- Hypothesis 2.1 of the paper, used only in the numerical substitutions. -/
def Hypothesis21 : Prop :=
  ∀ x y : ℝ, 0 < x → 0 ≤ y → rankOmega x y x =
    if y ≤ x/2 then 2*x else x+y+x^2/(4*y)

def delta (a b t : ℝ) :=
  (1/4:ℝ) * max (min a t ^ 2 / max a t - a^2 / (b+t)) 0

theorem profile (H : Hypothesis21) (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 < t) :
    P a b t = (if b+t ≤ a/2 then 2*a else a+(b+t)+a^2/(4*(b+t))) ∧
    S a b t = a+(b+t)+(min a t)^2/(4*max a t) := by
  refine ⟨H _ _ ha (by positivity),?_⟩
  have hk := lt_min ha ht
  have hl : min a t ≤ max a t := min_le_max
  rw [S,H _ _ hk (hk.le.trans hl),if_neg (by linarith)]
  linarith [min_add_max a t]

theorem delta_eq (H : Hypothesis21) (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 < t) :
    max (S a b t-P a b t) 0 = delta a b t := by
  obtain ⟨hp,hs⟩ := profile H ha hb ht
  rw [hp,hs,delta]
  have hu : 0 < b+t := by positivity
  by_cases h : b+t ≤ a/2
  · have hta : t ≤ a := by linarith
    have h₁ : t^2/(4*a) ≤ t/4 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ)<4*a)]
      nlinarith
    have h₂ : t^2/a ≤ t := (div_le_iff₀ ha).mpr (by nlinarith)
    have h₃ : t ≤ a^2/(b+t) := (le_div_iff₀ hu).mpr (by
      nlinarith [mul_le_mul hta (show b+t ≤ a by linarith) hu.le ha.le])
    rw [if_pos h,min_eq_right hta,max_eq_left hta,max_eq_right (by linarith : a+(b+t)+t^2/(4*a)-2*a ≤ 0),
      max_eq_right (sub_nonpos.mpr (h₂.trans h₃)),mul_zero]
  · rw [if_neg h,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/4),mul_zero]
    congr 1
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem delta_pos (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 < t) :
    (a ≤ t → (0 < delta a b t ↔ 0 < b)) ∧
    (t < a → (0 < delta a b t ↔ a^3/t^2 < b+t)) := by
  have hu : 0 < b+t := by positivity
  have h₁ : 0 < delta a b t ↔ a^2/(b+t) < (min a t)^2/max a t := by
    rw [delta,mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<1/4)]
    simp
  rw [h₁]
  constructor
  · intro h
    rw [min_eq_left h,max_eq_right h,div_lt_div_iff₀ hu ht]
    constructor
    · intro hh
      by_contra! h'
      have : b=0 := by linarith
      subst b; linarith
    · intro hh; nlinarith [mul_pos (sq_pos_of_pos ha) hh]
  · intro h
    rw [min_eq_right h.le,max_eq_left h.le,div_lt_div_iff₀ hu ha,div_lt_iff₀ (sq_pos_of_pos ht)]
    ring_nf

theorem conditional_overhead (H : Hypothesis21) (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 < t) :
    PowerGrowth (ratioCost a b t) (delta a b t) ∧
    (a ≤ t → (polynomialOverhead a b t ↔ 0 < b)) ∧
    (t < a → (polynomialOverhead a b t ↔ a^3/t^2 < b+t)) := by
  have h := (overhead ha.le hb ht.le).1
  rw [delta_eq H ha hb ht] at h
  rw [polynomial_iff h]
  exact ⟨h,delta_pos ha hb ht⟩

end MatrixComplexity.PerExampleGradientClipping
