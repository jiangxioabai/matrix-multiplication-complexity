import MatrixComplexityLean.DeltaOptimalWork
import MatrixComplexityLean.ArithmeticCircuitDepth
import MatrixComplexityLean.ArithmeticCircuitDivisionFree

/-!
# Vanishing work slack at a fixed depth bound

Minimizing work among circuits that satisfy one common depth bound
retains that bound when passing from every positive exponent slack to an
error tending to zero.
-/

namespace MatrixComplexity.DeltaRule

open AsymptoticCosts Filter
open scoped Topology

theorem exists_compiledDelta_growth_of_uniform_depth (m : ℕ → ℕ) (depthLimit : ℕ → ℝ)
    {b : ℝ} (hb : 0 < b) (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hmLower : LowerBound (fun N => (m N : ℝ)) b)
    (hmUpper : Admissible (fun N => (m N : ℝ)) b)
    (hupper : ∀ ε > (0 : ℝ), ∃ A > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ∃ C : ArithmeticDeltaCircuit N N (m N), C.Computes ∧ C.program.DivisionFree ∧
        (C.program.depth : ℝ) ≤ depthLimit N ∧
        (C.program.arithmeticCount : ℝ) ≤ A * (N : ℝ) ^ (1 - b + poweredOuterRankExponent b + ε)) :
    ∃ error : ℕ → ℝ, Tendsto error atTop (𝓝 0) ∧ ∀ᶠ N : ℕ in atTop,
      ∃ C : ArithmeticDeltaCircuit N N (m N), C.Computes ∧ C.program.DivisionFree ∧
        (C.program.depth : ℝ) ≤ depthLimit N ∧
        (C.program.arithmeticCount : ℝ) = (N : ℝ) ^ (1 - b + poweredOuterRankExponent b + error N) := by
  let work (N : ℕ) : Set ℕ := {w |
    ∃ C : ArithmeticDeltaCircuit N N (m N), C.Computes ∧ C.program.DivisionFree ∧
      (C.program.depth : ℝ) ≤ depthLimit N ∧ C.program.arithmeticCount = w}
  let minimum (N : ℕ) : ℕ := sInf (work N)
  have hexists : ∀ᶠ N : ℕ in atTop, (work N).Nonempty := by
    obtain ⟨_, _, hA⟩ := hupper 1 zero_lt_one
    exact hA.mono fun _ ⟨C, hC, hf, hd, _⟩ => ⟨C.program.arithmeticCount, C, hC, hf, hd, rfl⟩
  have hMinimum (N : ℕ) (hN : (work N).Nonempty) :
      ∃ C : ArithmeticDeltaCircuit N N (m N), C.Computes ∧ C.program.DivisionFree ∧
        (C.program.depth : ℝ) ≤ depthLimit N ∧ C.program.arithmeticCount = minimum N :=
    csInf_mem hN
  have hAllExists : ∀ᶠ N : ℕ in atTop, (deltaWorkSet N N (m N)).Nonempty :=
    hexists.mono fun N hN => by
      obtain ⟨C, hC, _, _, hWork⟩ := hMinimum N hN
      exact ⟨minimum N, C, hC, hWork⟩
  have hlower : LowerBound (fun N => (minimum N : ℝ)) (1 - b + poweredOuterRankExponent b) := by
    intro ε hε
    filter_upwards [hexists, minimumDeltaWork_lowerBound m hb hbudget hmLower hmUpper hAllExists ε hε]
      with N hN hLower
    obtain ⟨C, hC, _, _, hWork⟩ := hMinimum N hN
    exact hLower.trans (Nat.cast_le.mpr ((minimumDeltaWork_le C hC).trans_eq hWork))
  have hAdmissible : Admissible (fun N => (minimum N : ℝ)) (1 - b + poweredOuterRankExponent b) := by
    intro ε hε
    obtain ⟨A, hA, hcost⟩ := hupper ε hε
    refine ⟨A, hA, hcost.mono ?_⟩
    intro N hN
    obtain ⟨C, hC, hf, hd, hCount⟩ := hN
    have hInf : minimum N ≤ C.program.arithmeticCount :=
      csInf_le (OrderBot.bddBelow (work N)) ⟨C, hC, hf, hd, rfl⟩
    exact (Nat.cast_le.mpr hInf).trans hCount
  obtain ⟨error, herror, hGrowth⟩ := exists_tendsto_zero_rpow_of_upper_lower hAdmissible hlower
  refine ⟨error, herror, ?_⟩
  filter_upwards [hexists, hGrowth] with N hN hSize
  obtain ⟨C, hC, hf, hd, hWork⟩ := hMinimum N hN
  exact ⟨C, hC, hf, hd, (congrArg (fun w : ℕ => (w : ℝ)) hWork).trans hSize⟩

end MatrixComplexity.DeltaRule
