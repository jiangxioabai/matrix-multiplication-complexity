import MatrixComplexityLean.PolynomialAttentionClosedForm

/-! # Conditional crossover and strict separation -/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention

open DeltaRule

def alpha (r : ℕ) := 4*(Real.sqrt 2 - 1) / (r:ℝ)
def root := 2*(Real.sqrt 2-1)

variable {a b : ℝ} {σ : ℕ}

theorem root_spec : 0 < root ∧ root < 1 ∧ 1+root+root^2/4 = 2 := by
  have hp := Real.sqrt_nonneg 2
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold root
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

theorem alpha_eq (σ : ℕ) : alpha (2*σ) = root / σ := by
  unfold alpha root
  push_cast
  ring

theorem alpha_lt_half (hσ : 2 ≤ σ) : alpha (2*σ) < 1/2 := by
  have hs : (2:ℝ) ≤ σ := by exact_mod_cast hσ
  rw [alpha_eq, div_lt_iff₀ (by linarith)]
  linarith [root_spec.2.1]

theorem root_compare (H : Hypothesis23) (hb : 0 < b) (hl : b ≤ root) :
    poweredOuterRankExponent b = 1+b+b^2/4 ∧ 1+b+b^2/4 ≤ 2 ∧
    (b < root → 1+b+b^2/4 < 2) := by
  refine ⟨short_formula H hb (hl.trans root_spec.2.1.le), ?_, ?_⟩
  · nlinarith [root_spec.2.2]
  · intro h; nlinarith [root_spec.2.2]

theorem two_le_long (H : Hypothesis23) (hb : root ≤ b) : 2 ≤ poweredOuterRankExponent b := by
  have hp := root_spec.1.trans_le hb
  rcases le_total b 1 with h|h
  · rw [short_formula H hp h]
    nlinarith [root_spec.1,root_spec.2.2]
  · exact (by linarith : (2:ℝ) ≤ 1+b).trans (one_add_le_poweredOuterRankExponent hp)

theorem upper_first (H : Hypothesis23) (hσ : 2 ≤ σ) (ha : 0 < a) (hl : a ≤ alpha (2*σ)) :
    upper σ a = 1+(σ:ℝ)*a+((σ:ℝ)*a)^2/4 ∧
    (a < alpha (2*σ) → upper σ a < 2) := by
  have hp : (0:ℝ)<σ := by exact_mod_cast (by omega : 0 < σ)
  have hb : (σ:ℝ)*a ≤ root := by
    rw [alpha_eq] at hl
    rwa [mul_comm, ← le_div_iff₀ hp]
  obtain ⟨he,hle,hlt⟩ := root_compare H (mul_pos hp ha) hb
  rw [upper, he, min_eq_right (hle.trans (two_le_rectangularRankExponent ha.le))]
  refine ⟨rfl, ?_⟩
  intro h
  apply hlt
  rwa [mul_comm, ← lt_div_iff₀ hp, ← alpha_eq]

theorem upper_second (H : Hypothesis23) (hσ : 2 ≤ σ) (ha : 0 < a) (ha' : a ≤ 1)
    (hl : alpha (2*σ) ≤ a) : upper σ a = rectangularRankExponent a := by
  have hs : (2:ℝ) ≤ σ := by exact_mod_cast hσ
  have hp : 0 < (σ:ℝ) := by linarith
  have hb : root ≤ (σ:ℝ)*a := by
    rw [alpha_eq] at hl
    rwa [mul_comm, ← div_le_iff₀ hp]
  apply min_eq_left
  rcases le_total a (1/2) with h|h
  · rw [middle_half H ha h]
    exact two_le_long H hb
  · have hsa := mul_pos hp ha
    have hlow := mul_le_mul_of_nonneg_left
      (two_le_rectangularRankExponent (one_div_pos.mpr hsa).le) hsa.le
    rw [middle_over_half H h ha', poweredOuterRankExponent_eq hsa
        ⟨_,rectangularRankAdmissible_entrywise (one_div_pos.mpr hsa).le⟩]
    apply le_trans _ hlow
    have hdiv : 1/(4*a) ≤ 1/2 := by
      apply one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hs ha.le]

/-- Proposition 6.2, including equality of the two expressions at the crossover. -/
theorem explicit_upper (H : Hypothesis23) (hσ : 2 ≤ σ) (ha : 0 < a) (ha' : a ≤ 1) :
    (a ≤ alpha (2*σ) → upper σ a = 1+(σ:ℝ)*a+((σ:ℝ)*a)^2/4) ∧
    (alpha (2*σ) ≤ a → upper σ a = rectangularRankExponent a) :=
  ⟨fun h => (upper_first H hσ ha h).1, upper_second H hσ ha ha'⟩

theorem higher_gap (H : Hypothesis23) (hσ : 2 ≤ σ) (ha : 0 < a) (ha' : a < 1) :
    gamma 2 a < lower (2*σ-2) a ∧ lower (2*σ-2) a ≤ gamma (2*σ) a :=
  ⟨higher_strict H (by omega) ha ha', (gamma_bounds (by omega : 0<σ) ha ha'.le).1⟩

theorem low_width_separation (H : Hypothesis23) (hσ : 2 ≤ σ) (ha : 0 < a) (hl : a < alpha (2*σ)) :
    gamma 2 a < gamma (2*σ) a ∧ gamma (2*σ) a < rectangularRankExponent a := by
  have ha' : a < 1 := by linarith [alpha_lt_half hσ]
  obtain ⟨h1,h2⟩ := higher_gap H hσ ha ha'
  obtain ⟨_,hg⟩ := gamma_bounds (by omega : 0 < σ) ha ha'.le
  exact ⟨h1.trans_le h2, (hg.trans_lt ((upper_first H hσ ha hl.le).2 hl)).trans_le
    (two_le_rectangularRankExponent ha.le)⟩

end MatrixComplexity.ExactPolynomialAttention
