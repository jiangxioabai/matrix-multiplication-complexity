import MatrixComplexityLean.VerificationAnalyticRank

/-!
# Fixing the unused inputs of a Delta circuit

An input coordinate can be identified with an active coordinate or fixed to
a real constant. This preserves the arithmetic gates and gives the same
values and regularity as the original program on the substituted input.
-/

noncomputable section

namespace MatrixComplexity.MatrixProductVerification.AnalyticRank

variable {X Y : Type*}

/-- Evaluate each original input coordinate after fixing some coordinates. -/
def substitutedInput (replace : X → ℝ ⊕ Y) (input : Y → ℝ) : X → ℝ :=
  fun x => (replace x).elim id input

/-- Substitute an input instruction and preserve all other instructions. -/
def Gate.substituteInputs {n : ℕ} (replace : X → ℝ ⊕ Y) : Gate X n → Gate Y n
  | .constant c => .constant c
  | .input x => (replace x).elim .constant .input
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .unary op a => .unary op a
  | .binary op a b => .binary op a b

/-- Apply the input substitution without modifying register indices. -/
def Program.substituteInputs (replace : X → ℝ ⊕ Y) : {n : ℕ} → Program X n → Program Y n
  | _, .empty => .empty
  | _, .push prev gate => .push (prev.substituteInputs replace) (gate.substituteInputs replace)

@[simp] theorem Program.eval_substituteInputs {n : ℕ} (P : Program X n)
    (replace : X → ℝ ⊕ Y) (input : Y → ℝ) (g : Fin n) :
    (P.substituteInputs replace).eval input g = P.eval (substitutedInput replace input) g := by
  induction P with
  | empty => exact Fin.elim0 g
  | push prev gate ih =>
    refine Fin.cases ?_ ih g
    simp only [Program.substituteInputs, Program.eval, Program.runWith, Fin.cons_zero]
    change (gate.substituteInputs replace).runWith id input (· + ·) (· - ·) Unary.value Binary.value
      ((prev.substituteInputs replace).eval input) =
      gate.runWith id (substitutedInput replace input) (· + ·) (· - ·) Unary.value Binary.value
        (prev.eval (substitutedInput replace input))
    cases gate with
    | input x => cases hx : replace x <;> simp [Gate.substituteInputs, Gate.runWith, substitutedInput, hx]
    | constant c => rfl
    | add a b => simp only [Gate.substituteInputs, Gate.runWith, ih]
    | sub a b => simp only [Gate.substituteInputs, Gate.runWith, ih]
    | unary op a => simp only [Gate.substituteInputs, Gate.runWith, ih]
    | binary op a b => simp only [Gate.substituteInputs, Gate.runWith, ih]

@[simp] theorem Program.standardRegularAt_substituteInputs {n : ℕ} (P : Program X n)
    (replace : X → ℝ ⊕ Y) (input : Y → ℝ) :
    (P.substituteInputs replace).StandardRegularAt input ↔
      P.StandardRegularAt (substitutedInput replace input) := by
  induction P with
  | empty => rfl
  | push prev gate ih =>
    cases gate with
    | input x => cases hx : replace x <;>
        simp [Program.substituteInputs, Gate.substituteInputs, Program.StandardRegularAt, hx, ih]
    | constant c => simp [Program.substituteInputs, Gate.substituteInputs, Program.StandardRegularAt, ih]
    | add a b => simp [Program.substituteInputs, Gate.substituteInputs, Program.StandardRegularAt, ih]
    | sub a b => simp [Program.substituteInputs, Gate.substituteInputs, Program.StandardRegularAt, ih]
    | unary op a => simp [Program.substituteInputs, Gate.substituteInputs, Program.StandardRegularAt, ih]
    | binary op a b => simp [Program.substituteInputs, Gate.substituteInputs, Program.StandardRegularAt, ih]

@[simp] theorem Program.nonlinearCount_substituteInputs {n : ℕ} (P : Program X n)
    (replace : X → ℝ ⊕ Y) : (P.substituteInputs replace).nonlinearCount = P.nonlinearCount := by
  induction P with
  | empty => rfl
  | push prev gate ih =>
    cases gate with
    | input x => cases hx : replace x <;>
        simp [Program.substituteInputs, Gate.substituteInputs, Program.nonlinearCount, Gate.nonlinearCost, hx, ih]
    | constant c => simp [Program.substituteInputs, Gate.substituteInputs, Program.nonlinearCount, Gate.nonlinearCost, ih]
    | add a b => simp [Program.substituteInputs, Gate.substituteInputs, Program.nonlinearCount, Gate.nonlinearCost, ih]
    | sub a b => simp [Program.substituteInputs, Gate.substituteInputs, Program.nonlinearCount, Gate.nonlinearCost, ih]
    | unary op a => simp [Program.substituteInputs, Gate.substituteInputs, Program.nonlinearCount, Gate.nonlinearCost, ih]
    | binary op a b => simp [Program.substituteInputs, Gate.substituteInputs, Program.nonlinearCount, Gate.nonlinearCost, ih]

end MatrixComplexity.MatrixProductVerification.AnalyticRank
