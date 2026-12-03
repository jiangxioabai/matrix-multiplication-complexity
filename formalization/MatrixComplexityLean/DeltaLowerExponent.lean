import MatrixComplexityLean.DeltaAmbientRestriction
import MatrixComplexityLean.DeltaExponentMonotonicity
import MatrixComplexityLean.DeltaRestrictionSizes

/-!
# The asymptotic work lower bound for batched Delta-Rule readouts

The rounded restriction fits the original stream at every valid size.
Changing the inner-size exponent by an arbitrarily small amount accounts
for subpolynomial variation in the number of channels.
-/

namespace MatrixComplexity.DeltaRule

open AsymptoticCosts Filter MatrixComplexity.MatrixProductVerification.AnalyticRank
open scoped Topology

private def extraRestrictionTokens (N m : ℕ) : ℕ :=
  N - restrictionSide m * (2 * restrictionRounds N m + 1)

private def extraRestrictionChannels (m : ℕ) : ℕ := m - restrictionSide m

abbrev RoundedDeltaToken (N m : ℕ) :=
  AmbientToken (restrictionRounds N m) (restrictionSide m) (extraRestrictionTokens N m)

abbrev RoundedDeltaChannel (m : ℕ) :=
  AmbientChannel (restrictionSide m) (extraRestrictionChannels m)

abbrev RoundedDeltaCoordinate (N m : ℕ) :=
  AmbientCoordinate (restrictionRounds N m) (restrictionSide m) (restrictionInner N m)
    (extraRestrictionTokens N m) 0 (extraRestrictionChannels m)

/-- The lower-bound restriction and its padding have the exact time, state
dimension, and channel count of the original problem. -/
theorem roundedAmbient_dimensions {N m : ℕ} (hm : m ≤ N) :
    (ambientSchedule (restrictionRounds N m) (restrictionSide m)
      (extraRestrictionTokens N m)).length = N ∧
    Fintype.card (AmbientRow (restrictionSide m) (restrictionInner N m) 0) = N ∧
    Fintype.card (RoundedDeltaChannel m) = m := by
  obtain ⟨hs, hp, ht, _⟩ := restrictionSizes_fit hm
  refine ⟨?_, ?_, ?_⟩
  · rw [ambientSchedule_length, extraRestrictionTokens, Nat.add_sub_of_le ht]
  · simpa only [ambientRow_card, Nat.add_zero] using hp
  · change Fintype.card (AmbientChannel (restrictionSide m) (extraRestrictionChannels m)) = m
    rw [ambientChannel_card, extraRestrictionChannels, Nat.add_sub_of_le hs]

/-- Approximate the limiting rectangular shape from below. This transfer
applies to both the standard and structured models of stream indices. -/
theorem lowerBound_of_finiteRestrictionRanks
    (m : ℕ → ℕ) (work : ℕ → ℝ) {b : ℝ} (hb : 0 < b)
    (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hmLower : LowerBound (fun N => (m N : ℝ)) b)
    (hmUpper : Admissible (fun N => (m N : ℝ)) b)
    (hfiniteAll : ∀ a : ℝ, 0 ≤ a → b * a < 1 →
      ∀ᶠ N : ℕ in atTop, (restrictionRounds N (m N) : ℝ) *
        ((restrictionSide (m N) : ℝ) ^ rectangularRankExponent a - 1) ≤ 2 * work N) :
    LowerBound work (1 - b + poweredOuterRankExponent b) := by
  let a₀ := 1 / b
  have ha₀ : 0 < a₀ := one_div_pos.mpr hb
  have hba₀ : b * a₀ = 1 := mul_div_cancel₀ _ hb.ne'
  have homega : poweredOuterRankExponent b = b * rectangularRankExponent a₀ :=
    poweredOuterRankExponent_eq hb ⟨_, rectangularRankAdmissible_entrywise ha₀.le⟩
  intro ε hε
  let δ := min (a₀ / 2) ((ε / 2) / b)
  let a := a₀ - δ
  have hδ : 0 < δ := lt_min (half_pos ha₀) (div_pos (half_pos hε) hb)
  have ha : 0 ≤ a :=
    sub_nonneg.mpr ((min_le_left _ _).trans (half_lt_self ha₀).le)
  have ha₁ : a < a₀ := sub_lt_self _ hδ
  have hba : b * a < 1 := (mul_lt_mul_of_pos_left ha₁ hb).trans_eq hba₀
  have hδb : b * δ ≤ ε / 2 := by
    calc
      b * δ ≤ b * ((ε / 2) / b) := mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le
      _ = ε / 2 := mul_div_cancel₀ _ hb.ne'
  have hωa : rectangularRankExponent a₀ ≤ rectangularRankExponent a + δ := by
    have heq : a + δ = a₀ := sub_add_cancel _ _
    simpa only [heq] using rectangularRankExponent_add_inner ha hδ.le
  have hωpos : 0 < rectangularRankExponent a :=
    (by norm_num : (0 : ℝ) < 2).trans_le (two_le_rectangularRankExponent ha)
  have hlocal := lowerBound_of_restrictionRank m work hb hωpos hbudget hmLower hmUpper
    (hfiniteAll a ha hba)
  have hexp : 1 - b + poweredOuterRankExponent b - ε ≤
      1 - b + b * rectangularRankExponent a - ε / 2 := by
    rw [homega]
    have h := mul_le_mul_of_nonneg_left hωa hb.le
    linarith [mul_add b (rectangularRankExponent a) δ]
  filter_upwards [hlocal (ε / 2) (half_pos hε), eventually_ge_atTop (1 : ℕ)] with N hn hN
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hexp).trans hn

/-- Theorem 3.1's work lower exponent in the fixed-gate, fixed-norm model
with structured ambient indices. The number of channels may grow as
`N^(b+o(1))` and the circuit depth is arbitrary. -/
theorem batchedDeltaWork_lowerBound
    (m registers : ℕ → ℕ) (work : ℕ → ℝ) {b β η : ℝ} (hb : 0 < b)
    (hη : 0 ≤ η) (hα : β * η ^ 2 ≠ 0) (hlambda : 1 - β * η ^ 2 ≠ 0)
    (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hmLower : LowerBound (fun N => (m N : ℝ)) b)
    (hmUpper : Admissible (fun N => (m N : ℝ)) b)
    (P : (N : ℕ) → Program (RoundedDeltaCoordinate N (m N)) (registers N))
    (out : (N : ℕ) → RoundedDeltaToken N (m N) → RoundedDeltaChannel (m N) →
      Fin (registers N))
    (hcorrect : ∀ᶠ N : ℕ in atTop, ComputesAmbientBDROn β η (P N) (out N))
    (hcount : ∀ᶠ N : ℕ in atTop, ((P N).nonlinearCount : ℝ) ≤ work N) :
    LowerBound work (1 - b + poweredOuterRankExponent b) := by
  refine lowerBound_of_finiteRestrictionRanks m work hb hbudget hmLower hmUpper ?_
  intro a ha hba
  have hvalid := eventually_validRestrictionSizes m hb hbudget hmLower
  filter_upwards [hvalid, eventually_innerExponent_fits m ha hba hbudget hmUpper,
    hcorrect, hcount] with N hdim hshape hc hcost
  have hρ := ambientBDR_rectangularExponent_gate_lowerBound β η hη (P N) (out N)
    hc hα hlambda hdim.2.2 hdim.1 ha hshape
  exact hρ.trans (mul_le_mul_of_nonneg_left hcost (by norm_num))

end MatrixComplexity.DeltaRule
