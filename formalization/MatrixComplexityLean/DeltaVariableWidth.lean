import MatrixComplexityLean.DeltaExponentMonotonicity
import MatrixComplexityLean.AsymptoticGrowth

/-!
# Absorbing the variable value width in the Delta upper bound

A stream with `N^(b+o(1))` value channels fits inside an arbitrarily
slightly larger powered shape. The cost exponent of that larger shape
approaches the paper's exponent as the padding exponent tends to zero.
-/

namespace MatrixComplexity.DeltaRule

open AsymptoticCosts Filter

theorem rectangularRankExponent_mono {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) :
    rectangularRankExponent a ≤ rectangularRankExponent c := by
  have hsome : {τ | RectangularRankAdmissible c τ}.Nonempty :=
    ⟨2 + c, rectangularRankAdmissible_entrywise (ha.trans hac)⟩
  have hbelow : BddBelow {τ | RectangularRankAdmissible a τ} :=
    ⟨0, fun _ ht => rectangularRankAdmissible_nonneg ht⟩
  refine le_csInf hsome (fun τ ht => ?_)
  exact csInf_le hbelow ((show RectangularRankAdmissible c τ from ht).restrict_inner hac)

theorem poweredOuterRankExponent_expanded {b c : ℝ} (hb : 0 < b) (hbc : b ≤ c) :
    poweredOuterRankExponent c ≤ poweredOuterRankExponent b +
      (c - b) * rectangularRankExponent (1 / b) := by
  have hc := hb.trans_le hbc
  have hab : 0 ≤ 1 / b := (one_div_pos.mpr hb).le
  have hac : 0 ≤ 1 / c := (one_div_pos.mpr hc).le
  have hreciprocal : 1 / c ≤ 1 / b := one_div_le_one_div_of_le hb hbc
  rw [poweredOuterRankExponent_eq hc ⟨_, rectangularRankAdmissible_entrywise hac⟩,
    poweredOuterRankExponent_eq hb ⟨_, rectangularRankAdmissible_entrywise hab⟩]
  calc
    c * rectangularRankExponent (1 / c) ≤ c * rectangularRankExponent (1 / b) :=
      mul_le_mul_of_nonneg_left (rectangularRankExponent_mono hac hreciprocal) hc.le
    _ = _ := by ring

/-- The padded square inverse uses no larger exponent budget than the
expanded rectangular computation, up to the chosen square-circuit slack. -/
theorem squareExponent_scaled_le_expanded_budget {b c η : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1)
    (hbc : b ≤ c) :
    c * (rectangularRankExponent 1 + η) ≤ poweredOuterRankExponent b +
      (c - b) * rectangularRankExponent (1 / b) + c * η := by
  have hbrecip : 1 ≤ 1 / b := (le_div_iff₀ hb).mpr (by simpa only [one_mul] using hb₁)
  rw [poweredOuterRankExponent_eq hb ⟨_, rectangularRankAdmissible_entrywise (one_div_pos.mpr hb).le⟩]
  calc
    c * (rectangularRankExponent 1 + η) ≤ c * (rectangularRankExponent (1 / b) + η) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (rectangularRankExponent_mono zero_le_one hbrecip) (le_refl η)) (hb.le.trans hbc)
    _ = _ := by ring

/-- Choose one fixed padding exponent for a whole nonuniform family. -/
theorem exists_width_padding_exponent (width : ℕ → ℕ) {b ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hwidth : Admissible (fun N => (width N : ℝ)) b) :
    ∃ c : ℝ, b < c ∧ poweredOuterRankExponent c < poweredOuterRankExponent b + ε ∧
      ∀ᶠ N : ℕ in atTop, width N ≤ ⌈(N : ℝ) ^ c⌉₊ := by
  let ω := rectangularRankExponent (1 / b)
  have hω : 0 ≤ ω := (by norm_num : (0 : ℝ) ≤ 2).trans
    (two_le_rectangularRankExponent (one_div_pos.mpr hb).le)
  have hω₁ : ω + 1 ≠ 0 := ne_of_gt (by linarith)
  have hden : 0 < 2 * (ω + 1) := mul_pos (by norm_num) (by linarith)
  let δ := ε / (2 * (ω + 1))
  have hδ : 0 < δ := div_pos hε hden
  refine ⟨b + δ, lt_add_of_pos_right _ hδ, ?_, ?_⟩
  · have hstep := poweredOuterRankExponent_expanded hb (le_add_of_nonneg_right hδ.le)
    have hδω : δ * ω < ε := by
      calc
        _ ≤ δ * (ω + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
        _ = ε / 2 := by dsimp [δ]; field_simp [hω₁] <;> ring
        _ < ε := half_lt_self hε
    rw [add_sub_cancel_left] at hstep
    exact hstep.trans_lt (by linarith only [hδω])
  · filter_upwards [eventually_le_rpow_of_admissible hwidth hδ] with N hN
    exact Nat.cast_le.mp (hN.trans (Nat.le_ceil _))

end MatrixComplexity.DeltaRule
