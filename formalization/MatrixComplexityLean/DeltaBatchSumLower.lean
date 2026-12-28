import MatrixComplexityLean.CoefficientAsymptoticSum
import MatrixComplexityLean.DeltaCanonicalIndex
import MatrixComplexityLean.VerificationReverseCompiler

/-!
# The full batched rank bound for actual Delta readouts

The normalized restriction supplies an exact direct-sum decomposition. The
sum inequality charges all the independent products in the lower bound.
-/

namespace MatrixComplexity.DeltaRule

open BilinearAlgorithms MatrixProductVerification.AnalyticRank

variable {h s p N d m : ℕ}

theorem restrictedReadouts_full_batch_gate_lowerBound {n : ℕ} (β η : ℝ)
    (P : Program (RestrictedCoordinate h s p) n) (out : RestrictedOutput h s → Fin n)
    (hRegular : P.StandardRegularAt (restrictedInputBase β η))
    (hCorrect : SolvesRestrictedReadouts β η P out)
    (hα : β * η ^ 2 ≠ 0) (hdecay : 1 - β * η ^ 2 ≠ 0) (hh : 0 < h) (hs : 1 < s)
    {a : ℝ} (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ p) :
    (h : ℝ) * (s : ℝ) ^ rectangularRankExponent a ≤ 2 * (P.nonlinearCount : ℝ) := by
  obtain ⟨shared⟩ := sharedProducts_of_standardProgram_correctOnRestriction β η P out hRegular hCorrect
  let batched := batchedCoefficientDecomposition_of_sharedProducts
    (sharedProducts_batchProducts_of_readouts β η hα hdecay shared)
  exact (equalRectangular_exactRank_sum hh hs ha hp (batchProduct_rankAtMost_of_decomposition batched)).trans
    (by exact_mod_cast P.rankBudget_le_twice_nonlinearCount)

/-- The actual coefficient decomposition given by the independent
readout restriction, before applying any sum inequality. -/
theorem finBDR_direct_sum_decomposition {n : ℕ} (β η : ℝ) (hη : 0 ≤ η)
    (P : Program (FinDeltaCoordinate N d m) n) (out : Fin N → Fin m → Fin n)
    (hCorrect : ComputesFinBDROn β η P out) (hα : β * η ^ 2 ≠ 0) (hdecay : 1 - β * η ^ 2 ≠ 0)
    (hs : 1 < s) (ht : s * (2 * h + 1) ≤ N) (hr : 2 * s + p ≤ d) (hc : s ≤ m) :
    CoefficientRankAtMost (batchProductCoefficients h s p s) (2 * P.nonlinearCount) := by
  let et := N - s * (2 * h + 1)
  let er := d - (2 * s + p)
  let ec := m - s
  have hN : (ambientSchedule h s et).length = N := by
    rw [ambientSchedule_length]
    exact Nat.add_sub_of_le ht
  have hd : Fintype.card (AmbientRow s p er) = d := by
    rw [ambientRow_card]
    exact Nat.add_sub_of_le hr
  have hm : Fintype.card (AmbientChannel s ec) = m := by
    rw [ambientChannel_card]
    exact Nat.add_sub_of_le hc
  have hsPos : 0 < s := zero_lt_one.trans hs
  let ambient := canonicalProgramInAmbient hN hd hm P
  let active := ambient.substituteInputs (ambientInputSubstitution β η hsPos)
  let outAmbient := canonicalOutputsInAmbient hN hm out
  have hAmbient : ComputesAmbientBDROn β η ambient outAmbient :=
    computesAmbientBDROn_of_computesFinBDROn β η hη hN hd hm P out hCorrect
  have hActive : ComputesActiveBDROn β η active (fun t c => outAmbient (.inl t) (.inl c)) :=
    computesActiveBDROn_of_computesAmbientBDROn β η hη hsPos ambient outAmbient hAmbient
  obtain ⟨hRegular, hRestricted⟩ := computesActiveBDROn_satisfies_restriction β η hη active _ hActive
  obtain ⟨shared⟩ := sharedProducts_of_standardProgram_correctOnRestriction
    β η active _ hRegular hRestricted
  have D := batchedCoefficientDecomposition_of_sharedProducts
    (sharedProducts_batchProducts_of_readouts β η hα hdecay shared)
  obtain ⟨ι,S,a,b,c,hw,he⟩ := batchProduct_rankAtMost_of_decomposition D
  refine ⟨ι,S,a,b,c,?_,he⟩
  have hle := hw.trans active.rankBudget_le_twice_nonlinearCount
  simpa only [active, ambient, Program.nonlinearCount_substituteInputs,
    canonicalProgramInAmbient_nonlinearCount] using hle

/-- The finite lower bound in Theorem 5.4's model, strengthened by the full
sum inequality. The input and output indices are the ordinary stream indices. -/
theorem finBDR_full_batch_gate_lowerBound {n : ℕ} (β η : ℝ) (hη : 0 ≤ η)
    (P : Program (FinDeltaCoordinate N d m) n) (out : Fin N → Fin m → Fin n)
    (hCorrect : ComputesFinBDROn β η P out) (hα : β * η ^ 2 ≠ 0) (hdecay : 1 - β * η ^ 2 ≠ 0)
    (hh : 0 < h) (hs : 1 < s) (ht : s * (2 * h + 1) ≤ N) (hr : 2 * s + p ≤ d) (hc : s ≤ m)
    {a : ℝ} (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ p) :
    (h : ℝ) * (s : ℝ) ^ rectangularRankExponent a ≤ 2 * (P.nonlinearCount : ℝ) := by
  have h := finBDR_direct_sum_decomposition β η hη P out hCorrect hα hdecay hs ht hr hc
  simpa using equalRectangular_exactRank_sum hh hs ha hp h

/-- Exact real bilinear rank of h independent products on disjoint
variables. -/
noncomputable def directSumRank (h s p : ℕ) :=
  sInf {r : ℕ | CoefficientRankAtMost (batchProductCoefficients h s p s) r}

/-- Theorem 5.4. The weight vector (log s, log p, log s) is written
in normalized form using the aspect ratio log p / log s. The sum
inequality here also yields the stronger bound without the subtraction. -/
theorem finite_delta_direct_sum {n : ℕ} (β η : ℝ) (hη : 0 < η)
    (P : Program (FinDeltaCoordinate N d m) n) (out : Fin N → Fin m → Fin n)
    (hCorrect : ComputesFinBDROn β η P out) (hα : β * η ^ 2 ≠ 0) (hdecay : β * η ^ 2 ≠ 1)
    (hh : 0 < h) (hs : 1 < s) (hp : 1 < p)
    (ht : s * (2 * h + 1) ≤ N) (hr : 2 * s + p ≤ d) (hc : s ≤ m) :
    directSumRank h s p ≤ 2 * P.arithmeticCount ∧
      (h : ℝ) * (Real.exp (Real.log s *
        rectangularRankExponent (Real.log p / Real.log s)) - 1) ≤ (directSumRank h s p : ℝ) := by
  have hD := finBDR_direct_sum_decomposition β η hη.le P out hCorrect hα
    (sub_ne_zero.mpr hdecay.symm) hs ht hr hc
  let ranks := {r : ℕ | CoefficientRankAtMost (batchProductCoefficients h s p s) r}
  have hmin : directSumRank h s p ∈ ranks := csInf_mem ⟨_,hD⟩
  have hl := equalRectangular_borderRank_sum_log hh hs (zero_lt_one.trans hp)
    (subset_closure (show CoefficientRankAtMost (batchProductCoefficients h s p s) (directSumRank h s p) from hmin))
  have hw : P.nonlinearCount ≤ P.arithmeticCount := by
    clear hD hCorrect out
    induction P with
    | empty => rfl
    | push P g ih =>
      have hg : g.nonlinearCost ≤ g.arithmeticCost := by
        cases g <;> simp [Gate.nonlinearCost,Gate.arithmeticCost]
      exact Nat.add_le_add ih hg
  refine ⟨(csInf_le (OrderBot.bddBelow ranks) hD).trans (Nat.mul_le_mul_left _ hw),?_⟩
  rw [← Real.rpow_def_of_pos (Nat.cast_pos.mpr (zero_lt_one.trans hs))]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Nat.cast_nonneg h)).trans hl

end MatrixComplexity.DeltaRule
