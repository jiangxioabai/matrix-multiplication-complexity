import MatrixComplexityLean.DeltaCanonicalLowerExponent
import MatrixComplexityLean.VerificationDefinableArithmetic
import MatrixComplexityLean.VerificationReverseCompiler

/-!
# Minimum work of the real Delta readout computation

The circuit class permits real constants and only arithmetic operations.
The fixed-key lower bound applies to a work-minimizing circuit for all
inputs, since that circuit also computes every normalized instance.
-/

namespace MatrixComplexity.DeltaRule

open AsymptoticCosts Filter Set MatrixComplexity.MatrixProductVerification.AnalyticRank
open scoped Topology

structure ArithmeticDeltaCircuit (N d m : ℕ) where
  registers : ℕ
  program : Program (FinDeltaCoordinate N d m) registers
  output : Fin N → Fin m → Fin registers

def ArithmeticDeltaCircuit.Computes {N d m : ℕ} (C : ArithmeticDeltaCircuit N d m) : Prop :=
  C.program.UsesPrimitives univ ∅ ∧
    ∀ input, C.program.StandardRegularAt input ∧
      ∀ t c, C.program.eval input (C.output t c) = finDeltaReadoutAt input t c

abbrev deltaWorkSet (N d m : ℕ) : Set ℕ :=
  {w | ∃ C : ArithmeticDeltaCircuit N d m, C.Computes ∧ C.program.arithmeticCount = w}

noncomputable def minimumDeltaWork (N d m : ℕ) : ℕ := sInf (deltaWorkSet N d m)

theorem minimumDeltaWork_le {N d m : ℕ} (C : ArithmeticDeltaCircuit N d m) (h : C.Computes) :
    minimumDeltaWork N d m ≤ C.program.arithmeticCount :=
  csInf_le (OrderBot.bddBelow _) ⟨C, h, rfl⟩

private theorem nonlinearCount_le_arithmeticCount {X : Type*} {n : ℕ}
    (program : Program X n) : program.nonlinearCount ≤ program.arithmeticCount := by
  induction program with
  | empty => rfl
  | push P gate ih =>
    have hg : gate.nonlinearCost ≤ gate.arithmeticCost := by
      cases gate <;> simp [Gate.nonlinearCost, Gate.arithmeticCost]
    exact Nat.add_le_add ih hg

private noncomputable def chooseMinimumDeltaCircuit (N d m : ℕ) : ArithmeticDeltaCircuit N d m := by
  classical
  exact if h : (deltaWorkSet N d m).Nonempty then
    (csInf_mem h : ∃ C : ArithmeticDeltaCircuit N d m, C.Computes ∧
      C.program.arithmeticCount = minimumDeltaWork N d m).choose
  else ⟨1, Program.empty.push (.constant 0), fun _ _ => 0⟩

private theorem chooseMinimumDeltaCircuit_spec {N d m : ℕ} (h : (deltaWorkSet N d m).Nonempty) :
    (chooseMinimumDeltaCircuit N d m).Computes ∧
      (chooseMinimumDeltaCircuit N d m).program.arithmeticCount = minimumDeltaWork N d m := by
  unfold chooseMinimumDeltaCircuit
  rw [dite_eq_left h]
  exact (csInf_mem h : ∃ C : ArithmeticDeltaCircuit N d m, C.Computes ∧
    C.program.arithmeticCount = minimumDeltaWork N d m).choose_spec

/-- The canonical lower bound applies to the minimum in the all-real
arithmetic model whenever a circuit exists eventually. -/
theorem minimumDeltaWork_lowerBound (m : ℕ → ℕ) {b : ℝ} (hb : 0 < b)
    (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hmLower : LowerBound (fun N => (m N : ℝ)) b)
    (hmUpper : Admissible (fun N => (m N : ℝ)) b)
    (hexists : ∀ᶠ N : ℕ in atTop, (deltaWorkSet N N (m N)).Nonempty) :
    LowerBound (fun N => (minimumDeltaWork N N (m N) : ℝ))
      (1 - b + poweredOuterRankExponent b) := by
  rw [poweredOuterRankExponent_eq_longFirst hb]
  let best (N : ℕ) := chooseMinimumDeltaCircuit N N (m N)
  refine finBatchedDeltaWork_lowerBound m (fun N => (best N).registers)
    (fun N => (minimumDeltaWork N N (m N) : ℝ)) (β := 1 / 2) (η := 1) hb
    (by norm_num) (by norm_num) (by norm_num) hbudget hmLower hmUpper
    (fun N => (best N).program) (fun N => (best N).output) ?_ ?_
  · filter_upwards [hexists] with N hN
    intro input _
    exact (chooseMinimumDeltaCircuit_spec hN).1.2 input
  · filter_upwards [hexists] with N hN
    have hbest := (chooseMinimumDeltaCircuit_spec hN).2
    exact_mod_cast ((nonlinearCount_le_arithmeticCount (best N).program).trans_eq hbest)

/-- Actual circuits with any positive exponent slack yield the tight
growth of the minimum, using the canonical fixed-domain lower bound. -/
theorem minimumDeltaWork_growth_of_upper_circuits (m : ℕ → ℕ) {b : ℝ} (hb : 0 < b)
    (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hmLower : LowerBound (fun N => (m N : ℝ)) b)
    (hmUpper : Admissible (fun N => (m N : ℝ)) b)
    (hupper : ∀ ε > (0 : ℝ), ∃ A > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ∃ C : ArithmeticDeltaCircuit N N (m N), C.Computes ∧
        (C.program.arithmeticCount : ℝ) ≤ A * (N : ℝ) ^ (1 - b + poweredOuterRankExponent b + ε)) :
    ∃ error : ℕ → ℝ, Tendsto error atTop (𝓝 0) ∧ ∀ᶠ N : ℕ in atTop,
      (minimumDeltaWork N N (m N) : ℝ) = (N : ℝ) ^ (1 - b + poweredOuterRankExponent b + error N) := by
  have hexists : ∀ᶠ N : ℕ in atTop, (deltaWorkSet N N (m N)).Nonempty := by
    obtain ⟨_, _, hA⟩ := hupper 1 zero_lt_one
    exact hA.mono fun _ ⟨C, hC, _⟩ => ⟨C.program.arithmeticCount, C, hC, rfl⟩
  apply exists_tendsto_zero_rpow_of_upper_lower ?_
    (minimumDeltaWork_lowerBound m hb hbudget hmLower hmUpper hexists)
  intro ε hε
  obtain ⟨A, hA, hcost⟩ := hupper ε hε
  refine ⟨A, hA, hcost.mono ?_⟩
  intro N hN
  obtain ⟨C, hC, hz⟩ := hN
  exact (Nat.cast_le.mpr (minimumDeltaWork_le C hC)).trans hz

end MatrixComplexity.DeltaRule
