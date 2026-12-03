import MatrixComplexityLean.DeltaCanonicalIndex
import MatrixComplexityLean.DeltaLowerExponent
import MatrixComplexityLean.DeltaRankSymmetry

/-!
# The Delta work lower bound in the original indices

Use the size choices and exponent transfer on the ordinary stream indexed
by token, state coordinate and value channel.
-/

namespace MatrixComplexity.DeltaRule

open AsymptoticCosts Filter MatrixComplexity.MatrixProductVerification.AnalyticRank

/-- Part (ii) of the main theorem in the canonical real stream model.
The coefficient decomposition exponent is at weights `(1,b,b)`. -/
theorem finBatchedDeltaWork_lowerBound
    (m registers : ℕ → ℕ) (work : ℕ → ℝ) {b β η : ℝ} (hb : 0 < b)
    (hη : 0 ≤ η) (hα : β * η ^ 2 ≠ 0) (hlambda : 1 - β * η ^ 2 ≠ 0)
    (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hmLower : LowerBound (fun N => (m N : ℝ)) b)
    (hmUpper : Admissible (fun N => (m N : ℝ)) b)
    (P : (N : ℕ) → Program (FinDeltaCoordinate N N (m N)) (registers N))
    (out : (N : ℕ) → Fin N → Fin (m N) → Fin (registers N))
    (hcorrect : ∀ᶠ N : ℕ in atTop, ComputesFinBDROn β η (P N) (out N))
    (hcount : ∀ᶠ N : ℕ in atTop, ((P N).nonlinearCount : ℝ) ≤ work N) :
    LowerBound work (1 - b + sInf {τ | LongFirstRankBigO b τ}) := by
  rw [← poweredOuterRankExponent_eq_longFirst hb]
  refine lowerBound_of_finiteRestrictionRanks m work hb hbudget hmLower hmUpper ?_
  intro a ha hba
  have hvalid := eventually_validRestrictionSizes m hb hbudget hmLower
  filter_upwards [hvalid, hbudget, eventually_innerExponent_fits m ha hba hbudget hmUpper,
    hcorrect, hcount] with N hdim hbudgetN hshape hc hcost
  obtain ⟨hchan, hrow, htime, _⟩ := restrictionSizes_fit hbudgetN
  have hρ := finBDR_rectangularExponent_gate_lowerBound β η hη (P N) (out N)
    hc hα hlambda hdim.2.2 hdim.1 htime hrow.le hchan ha hshape
  exact hρ.trans (mul_le_mul_of_nonneg_left hcost (by norm_num))

end MatrixComplexity.DeltaRule
