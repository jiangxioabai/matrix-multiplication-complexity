import MatrixComplexityLean.DivisionFreeProgramConversion
import MatrixComplexityLean.RectangularRankProgramGrowth
import MatrixComplexityLean.CoefficientRankIndex

/-!
# Equality of the real rectangular rank and work exponents

The arithmetic lower bound counts actual gates of a division-free circuit.
The upper bound uses the recursively compiled rank-power circuits with
arbitrarily small positive exponent slack.
-/

namespace MatrixComplexity.DeltaRule

open BilinearAlgorithms Filter MatrixProductVerification.AnalyticRank

def RectangularWorkAdmissible (a τ : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    ∃ (n : ℕ) (P : ArithmeticCircuits.MatrixProgram ℝ N ⌈(N : ℝ) ^ a⌉₊ N n)
        (out : Fin N → Fin N → Fin n),
      (P.arithmeticCost : ℝ) ≤ C * (N : ℝ) ^ (τ + ε) ∧
      ∀ (A : Mat N ⌈(N : ℝ) ^ a⌉₊ ℝ) (B : Mat ⌈(N : ℝ) ^ a⌉₊ N ℝ) i j,
        P.eval (RingHom.id ℝ) (fun l => A l.1 l.2) (fun r => B r.1 r.2) (out i j) = (A * B) i j

theorem RectangularWorkAdmissible.to_rank {a τ : ℝ} (h : RectangularWorkAdmissible a τ) :
    RectangularRankAdmissible a τ := by
  intro ε hε
  obtain ⟨C, hC, hcases⟩ := h ε hε
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hcases] with N hN
  obtain ⟨_, P, out, hcost, hcorrect⟩ := hN
  have hrank := coefficientRankAtMost_of_rankAtMost
    (ArithmeticCircuits.matrixProductPairing_rankAtMost_of_correct P out hcorrect)
  obtain ⟨ι, terms, first, second, last, hcard, hcoeff⟩ := hrank
  obtain ⟨left, right, output, hterms⟩ := exists_fin_rank_terms_of_card_le terms hcard first second last
  refine ⟨2 * P.multiplications, ⟨⟨left, right, output, ?_⟩⟩, ?_⟩
  · intro x y z
    simpa only [coefficientTensor, coefficientFlattening, matrixProductPairing_matrixUnit,
      rectangularCoefficients] using (hcoeff (x, y, z)).trans (hterms x y z)
  · rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    have hmul : (P.multiplications : ℝ) ≤ P.arithmeticCost := by
      exact_mod_cast P.multiplications_le_arithmeticCost
    exact mul_le_mul_of_nonneg_left (hmul.trans hcost) (by norm_num)

theorem rectangularWorkAdmissible_rankExponent {a : ℝ} (ha : 0 ≤ a) :
    RectangularWorkAdmissible a (rectangularRankExponent a) := by
  intro ε hε
  obtain ⟨C, _, hC, _, hfam⟩ :=
    RectangularRankPowerProgram.asymptoticPrograms_near_rectangularRankExponent ha hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hfam] with N hN
  obtain ⟨n, P, out, hfree, hcost, _, hcorrect⟩ := hN
  obtain ⟨Q, hcostQ, heval⟩ := P.exists_arithmeticProgram hfree
  refine ⟨n, Q, fun i j => out (i, j), by simpa only [hcostQ] using hcost, ?_⟩
  intro A B i j
  rw [heval]
  exact hcorrect (Sum.elim (fun x => A x.1 x.2) (fun y => B y.1 y.2)) i j

/-- The two exponent conventions agree over the reals. Arbitrary work
circuits appear in the definition, while the upper bound has logarithmic depth. -/
theorem rectangularArithmeticExponent_eq_rankExponent {a : ℝ} (ha : 0 ≤ a) :
    sInf {τ | RectangularWorkAdmissible a τ} = rectangularRankExponent a := by
  have hset : {τ | RectangularWorkAdmissible a τ}.Nonempty :=
    ⟨_, rectangularWorkAdmissible_rankExponent ha⟩
  have hbelow : BddBelow {τ | RectangularRankAdmissible a τ} :=
    ⟨0, fun _ h => rectangularRankAdmissible_nonneg h⟩
  have hlower (τ : ℝ) (hτ : RectangularWorkAdmissible a τ) : rectangularRankExponent a ≤ τ :=
    csInf_le hbelow hτ.to_rank
  exact le_antisymm
    (csInf_le ⟨_, hlower⟩ (rectangularWorkAdmissible_rankExponent ha)) (le_csInf hset hlower)

end MatrixComplexity.DeltaRule
