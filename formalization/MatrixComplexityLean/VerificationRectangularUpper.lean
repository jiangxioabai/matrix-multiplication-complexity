import MatrixComplexityLean.RectangularCircuitExponent
import MatrixComplexityLean.VerificationTreeUpperBound

/-!
# The one-comparison verification upper bound at the rectangular exponent

The compiled rectangular multiplication circuit is used as the actual
subprogram of the verifier. Subtraction, squaring, and summation add at
most three arithmetic gates per claimed entry and one comparison.
-/

namespace MatrixComplexity.MatrixProductVerification

open AnalyticRank BilinearAlgorithms DeltaRule Filter

abbrev RectangularVerifier (N d : ℕ) := ArithmeticDecisionTree
  ((Fin N × Fin d) ⊕ ((Fin d × Fin N) ⊕ (Fin N × Fin N))) 0

def VerifiesRectangular {N d : ℕ} (T : RectangularVerifier N d) : Prop :=
  ∀ (A : Mat N d ℝ) (B : Mat d N ℝ) (C : Mat N N ℝ),
    T.accepts .empty (Sum.elim (fun i => A i.1 i.2)
      (Sum.elim (fun j => B j.1 j.2) (fun l => C l.1 l.2))) ↔ A * B = C

/-- Real rectangular products have one-comparison verifiers with total
cost within any positive exponent slack of multiplication. -/
theorem eventually_exists_oneComparison_near_rectangularRankExponent {a ε : ℝ}
    (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ∃ T : RectangularVerifier N ⌈(N : ℝ) ^ a⌉₊,
        VerifiesRectangular T ∧ (∀ M, T.Legal M) ∧ T.comparisonBound = 1 ∧
        (T.maximumCost : ℝ) ≤ C * (N : ℝ) ^ (rectangularRankExponent a + ε) := by
  obtain ⟨Cw, hCw, hprograms⟩ := rectangularWorkAdmissible_rankExponent ha ε hε
  refine ⟨Cw + 4, by positivity, ?_⟩
  filter_upwards [hprograms, eventually_ge_atTop (1 : ℕ)] with N hprog hN
  obtain ⟨_, P, out, hwork, hcorrect⟩ := hprog
  obtain ⟨T, hTwork, hTcmp, hLegal, hTcorrect⟩ :=
    exists_legal_arithmeticDecisionTree_verifier P out hcorrect
  refine ⟨T, hTcorrect, hLegal, hTcmp, ?_⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hτ : 2 ≤ rectangularRankExponent a + ε :=
    (two_le_rectangularRankExponent ha).trans (le_add_of_nonneg_right hε.le)
  have hquad : (N : ℝ) ^ (2 : ℝ) ≤ (N : ℝ) ^ (rectangularRankExponent a + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN' hτ
  have hone : (1 : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := Real.one_le_rpow hN' (by norm_num)
  have hexact : (T.maximumCost : ℝ) = (P.arithmeticCost : ℝ) + 3 * (N : ℝ) ^ (2 : ℝ) + 1 := by
    rw [hTwork, Real.rpow_two]
    push_cast
    ring
  rw [hexact]
  nlinarith

end MatrixComplexity.MatrixProductVerification
