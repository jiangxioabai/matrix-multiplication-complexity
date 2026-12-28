import MatrixComplexityLean.ArithmeticCircuitDivisionFree
import Mathlib.Data.Fintype.EquivFin

/-!
# Named inputs for arithmetic programs

Each finite input label has a register. Reading those registers adds no
arithmetic work or dependency depth.
-/

noncomputable section

namespace MatrixComplexity.ArithmeticInputCode

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler

variable {X : Type*}

private def readProgram : (n : ℕ) → (Fin n → X) → Program X n
  | 0, _ => .empty
  | n + 1, labels => (readProgram n (fun i => labels i.succ)).push (.input (labels 0))

private theorem readProgram_eval (n : ℕ) (labels : Fin n → X) (input : X → ℝ) (i : Fin n) :
    (readProgram n labels).eval input i = input (labels i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [readProgram, Program.eval, Program.runWith, Gate.runWith]
    · simpa only [readProgram, Program.eval, Program.runWith, Fin.cons_succ] using
        ih (fun i => labels i.succ) j

private theorem readProgram_arithmeticCount (n : ℕ) (labels : Fin n → X) :
    (readProgram n labels).arithmeticCount = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [readProgram, Program.arithmeticCount, Gate.arithmeticCost, ih]

private theorem readProgram_wireDepth (n : ℕ) (labels : Fin n → X) (i : Fin n) :
    (readProgram n labels).wireDepth i = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [readProgram, Gate.wireDepth, Gate.runWith]
    · simpa only [readProgram, Program.wireDepth_push_succ] using ih (fun i => labels i.succ) j

private theorem readProgram_divisionFree (n : ℕ) (labels : Fin n → X) :
    (readProgram n labels).DivisionFree := by
  induction n with
  | zero => trivial
  | succ n ih => simp [readProgram, Gate.DivisionFree, ih]

/-- Load each formally named input, without arithmetic gates. -/
def inputCode (X : Type*) [Fintype X] : Code X X :=
  let e := Fintype.equivFin X
  (Code.ofProgram (readProgram (Fintype.card X) e.symm)).view e

@[simp] theorem inputCode_value [Fintype X] (input : X → ℝ) (x : X) :
    (inputCode X).value input x = input x := by
  simp [inputCode, readProgram_eval]

@[simp] theorem inputCode_portDepth [Fintype X] (x : X) : (inputCode X).portDepth x = 0 := by
  change (readProgram (Fintype.card X) (Fintype.equivFin X).symm).wireDepth ((Fintype.equivFin X) x) = 0
  exact readProgram_wireDepth _ _ _

@[simp] theorem inputCode_arithmeticCount [Fintype X] : (inputCode X).arithmeticCount = 0 := by
  simp [inputCode, readProgram_arithmeticCount]

@[simp] theorem inputCode_depth [Fintype X] : (inputCode X).program.depth = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (Program.depth_le_iff _ _).mpr
  intro i
  change (readProgram (Fintype.card X) (Fintype.equivFin X).symm).wireDepth i ≤ 0
  exact (readProgram_wireDepth _ _ i).le

@[simp] theorem inputCode_divisionFree [Fintype X] : (inputCode X).DivisionFree := by
  simp [inputCode, readProgram_divisionFree]

end MatrixComplexity.ArithmeticInputCode
