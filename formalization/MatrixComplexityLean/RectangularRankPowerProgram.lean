import MatrixComplexityLean.DeltaRankProductProgram
import MatrixComplexityLean.DeltaInputSubstitution
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.Log

/-!
# Restricting a rank-power program to the requested matrix shape

Rename the inputs in the active block and replace all other inputs by zero.
The powered program keeps its arithmetic gates and dependency depths. Its
outputs are viewed at the active row and column indices.
-/

noncomputable section

namespace MatrixComplexity.MatrixProductVerification.AnalyticRank

variable {X Y : Type*}

@[simp] theorem Program.arithmeticCount_substituteInputs {n : ℕ} (P : Program X n)
    (replace : X → ℝ ⊕ Y) : (P.substituteInputs replace).arithmeticCount = P.arithmeticCount := by
  induction P with
  | empty => rfl
  | push prev g ih =>
    cases g
    case input x =>
      cases hx : replace x <;>
        simp [Program.substituteInputs, Gate.substituteInputs, Program.arithmeticCount, Gate.arithmeticCost, hx, ih]
    all_goals simp [Program.substituteInputs, Gate.substituteInputs, Program.arithmeticCount, Gate.arithmeticCost, ih]

@[simp] theorem Program.wireDepth_substituteInputs {n : ℕ} (P : Program X n)
    (replace : X → ℝ ⊕ Y) : (P.substituteInputs replace).wireDepth = P.wireDepth := by
  induction P with
  | empty => rfl
  | push prev g ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Program.substituteInputs, Program.wireDepth_push_zero, ih]
      cases g
      case input x =>
        cases hx : replace x <;> simp [Gate.substituteInputs, Gate.wireDepth, Gate.runWith, hx]
      all_goals rfl
    · simp only [Program.substituteInputs, Program.wireDepth_push_succ, ih]

@[simp] theorem Program.depth_substituteInputs {n : ℕ} (P : Program X n)
    (replace : X → ℝ ⊕ Y) : (P.substituteInputs replace).depth = P.depth := by
  simp [Program.depth]

@[simp] theorem Program.divisionFree_substituteInputs {n : ℕ} (P : Program X n)
    (replace : X → ℝ ⊕ Y) : (P.substituteInputs replace).DivisionFree ↔ P.DivisionFree := by
  induction P with
  | empty => simp [Program.substituteInputs]
  | push prev g ih =>
    cases g
    case input x =>
      cases hx : replace x <;> simp [Program.substituteInputs, Gate.substituteInputs, Gate.DivisionFree, hx, ih]
    all_goals simp [Program.substituteInputs, Gate.substituteInputs, Gate.DivisionFree, ih]

end MatrixComplexity.MatrixProductVerification.AnalyticRank

namespace MatrixComplexity.DeltaRule.RectangularRankPowerProgram

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler

abbrev RectangularInput (m n p : ℕ) := RankBlockCircuit.CallInput (Fin m) (Fin n) (Fin p)
abbrev Input (N M : ℕ) := RectangularInput N M N
abbrev Output (N : ℕ) := Fin N × Fin N
abbrev PoweredRectangularInput (u v w k : ℕ) := RankProductProgram.Input (Fin u) (Fin v) (Fin w) k
abbrev PoweredInput (s p k : ℕ) := PoweredRectangularInput s p s k

def inputLeft {m n p : ℕ} (input : RectangularInput m n p → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => input (.inl (i, j))

def inputRight {m n p : ℕ} (input : RectangularInput m n p → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  fun i j => input (.inr (i, j))

def leftMatrix {N M : ℕ} (input : Input N M → ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  inputLeft input

def rightMatrix {N M : ℕ} (input : Input N M → ℝ) : Matrix (Fin M) (Fin N) ℝ :=
  inputRight input

private def tupleFin (d k : ℕ) : (Fin k → Fin d) ≃ Fin (d ^ k) :=
  (Fintype.equivFin (Fin k → Fin d)).trans (finCongr (by simp [Fintype.card_fun]))

/-- Select the active initial segment and its complementary padding. -/
def splitIndex {d k m : ℕ} (h : m ≤ d ^ k) :
    (Fin k → Fin d) ≃ Fin m ⊕ Fin (d ^ k - m) :=
  (tupleFin d k).trans ((finCongr (Nat.add_sub_of_le h)).symm.trans finSumFinEquiv.symm)

private def replaceEntry {A B C D Y : Type*} (named : A × B → Y) : A ⊕ C → B ⊕ D → ℝ ⊕ Y
  | .inl a, .inl b => .inr (named (a, b))
  | _, _ => .inl 0

/-- The substitution only renames input coordinates or replaces them by zero. -/
def paddedInputsThree {u v w k m n p : ℕ} (hm : m ≤ u ^ k) (hn : n ≤ v ^ k) (hp : p ≤ w ^ k) :
    PoweredRectangularInput u v w k → ℝ ⊕ RectangularInput m n p
  | .inl (i, j) => replaceEntry Sum.inl (splitIndex hm i) (splitIndex hn j)
  | .inr (i, j) => replaceEntry Sum.inr (splitIndex hn i) (splitIndex hp j)

def paddedInputs {s p k N M : ℕ} (hN : N ≤ s ^ k) (hM : M ≤ p ^ k) :
    PoweredInput s p k → ℝ ⊕ Input N M :=
  paddedInputsThree hN hM hN

private def leadingBlock {A B : Type*} (M : Matrix A B ℝ) (C D : Type*) :
    Matrix (A ⊕ C) (B ⊕ D) ℝ := Matrix.fromBlocks M 0 0 0

private theorem leadingBlock_mul {A B C P Q R : Type*} [Fintype B] [Fintype Q]
    (L : Matrix A B ℝ) (M : Matrix B C ℝ) :
    leadingBlock L P Q * leadingBlock M Q R = leadingBlock (L * M) P R := by
  simp [leadingBlock, Matrix.fromBlocks_multiply]

private theorem paddedLeft {u v w k m n p : ℕ} (hm : m ≤ u ^ k) (hn : n ≤ v ^ k) (hp : p ≤ w ^ k)
    (input : RectangularInput m n p → ℝ) :
    RankProductProgram.leftMatrix (substitutedInput (paddedInputsThree hm hn hp) input) =
      (leadingBlock (inputLeft input) (Fin (u ^ k - m)) (Fin (v ^ k - n))).submatrix
        (splitIndex hm) (splitIndex hn) := by
  ext i j
  cases hi : splitIndex hm i <;> cases hj : splitIndex hn j <;>
    simp [RankProductProgram.leftMatrix, substitutedInput, paddedInputsThree, replaceEntry,
      leadingBlock, Matrix.submatrix_apply, hi, hj, inputLeft]

private theorem paddedRight {u v w k m n p : ℕ} (hm : m ≤ u ^ k) (hn : n ≤ v ^ k) (hp : p ≤ w ^ k)
    (input : RectangularInput m n p → ℝ) :
    RankProductProgram.rightMatrix (substitutedInput (paddedInputsThree hm hn hp) input) =
      (leadingBlock (inputRight input) (Fin (v ^ k - n)) (Fin (w ^ k - p))).submatrix
        (splitIndex hn) (splitIndex hp) := by
  ext i j
  cases hi : splitIndex hn i <;> cases hj : splitIndex hp j <;>
    simp [RankProductProgram.rightMatrix, substitutedInput, paddedInputsThree, replaceEntry,
      leadingBlock, Matrix.submatrix_apply, hi, hj, inputRight]

abbrev RectangularDecomposition (u v w rank : ℕ) :=
  CoefficientDecomposition (rectangularCoefficients (I := Fin u) (J := Fin v) (K := Fin w)) (Fin rank)

section Restriction

variable {u v w rank k m n p : ℕ}

/-- Restrict each power dimension independently. Padding and output selection are wiring. -/
def restrictThree (D : RectangularDecomposition u v w rank)
    (hm : m ≤ u ^ k) (hn : n ≤ v ^ k) (hp : p ≤ w ^ k) :
    Code (RectangularInput m n p) (Fin m × Fin p) :=
  let c := RankProductProgram.code D k
  ⟨c.length, c.program.substituteInputs (paddedInputsThree hm hn hp),
    fun q => c.port ((splitIndex hm).symm (.inl q.1), (splitIndex hp).symm (.inl q.2))⟩

theorem restrictThree_correct (D : RectangularDecomposition u v w rank)
    (hm : m ≤ u ^ k) (hn : n ≤ v ^ k) (hp : p ≤ w ^ k)
    (input : RectangularInput m n p → ℝ) (i : Fin m) (j : Fin p) :
    (restrictThree D hm hn hp).value input (i, j) = (inputLeft input * inputRight input) i j := by
  let c := RankProductProgram.code D k
  let row := splitIndex hm
  let col := splitIndex hp
  change (c.program.substituteInputs (paddedInputsThree hm hn hp)).eval input
    (c.port (row.symm (.inl i), col.symm (.inl j))) = _
  rw [Program.eval_substituteInputs]
  change (RankProductProgram.code D k).value (substitutedInput (paddedInputsThree hm hn hp) input)
    (row.symm (.inl i), col.symm (.inl j)) = _
  rw [RankProductProgram.code_correct, paddedLeft, paddedRight, Matrix.submatrix_mul_equiv, leadingBlock_mul]
  simp [Matrix.submatrix_apply, row, col, leadingBlock]

@[simp] theorem restrictThree_length (D : RectangularDecomposition u v w rank)
    (hm : m ≤ u ^ k) (hn : n ≤ v ^ k) (hp : p ≤ w ^ k) :
    (restrictThree D hm hn hp).length = (RankProductProgram.code D k).length := rfl

@[simp] theorem restrictThree_arithmeticCount (D : RectangularDecomposition u v w rank)
    (hm : m ≤ u ^ k) (hn : n ≤ v ^ k) (hp : p ≤ w ^ k) :
    (restrictThree D hm hn hp).arithmeticCount = (RankProductProgram.code D k).arithmeticCount := by
  simp [restrictThree, Code.arithmeticCount]

@[simp] theorem restrictThree_nonlinearCount (D : RectangularDecomposition u v w rank)
    (hm : m ≤ u ^ k) (hn : n ≤ v ^ k) (hp : p ≤ w ^ k) :
    (restrictThree D hm hn hp).nonlinearCount = (RankProductProgram.code D k).nonlinearCount := by
  simp [restrictThree, Code.nonlinearCount]

@[simp] theorem restrictThree_depth (D : RectangularDecomposition u v w rank)
    (hm : m ≤ u ^ k) (hn : n ≤ v ^ k) (hp : p ≤ w ^ k) :
    (restrictThree D hm hn hp).program.depth = (RankProductProgram.code D k).program.depth := by
  simp [restrictThree]

theorem restrictThree_divisionFree (D : RectangularDecomposition u v w rank)
    (hm : m ≤ u ^ k) (hn : n ≤ v ^ k) (hp : p ≤ w ^ k) : (restrictThree D hm hn hp).DivisionFree := by
  simpa [restrictThree, Code.DivisionFree] using RankProductProgram.code_divisionFree D k

end Restriction

variable {s p rank : ℕ}

abbrev Decomposition (s p rank : ℕ) := RectangularDecomposition s p s rank

/-- Keep only the original rectangular input and output coordinates. -/
def restrict (D : Decomposition s p rank) {k N M : ℕ} (hN : N ≤ s ^ k) (hM : M ≤ p ^ k) :
    Code (Input N M) (Output N) :=
  restrictThree D hN hM hN

theorem restrict_correct (D : Decomposition s p rank) {k N M : ℕ}
    (hN : N ≤ s ^ k) (hM : M ≤ p ^ k) (input : Input N M → ℝ) (i j : Fin N) :
    (restrict D hN hM).value input (i, j) = (leftMatrix input * rightMatrix input) i j :=
  restrictThree_correct D hN hM hN input i j

@[simp] theorem restrict_length (D : Decomposition s p rank) {k N M : ℕ}
    (hN : N ≤ s ^ k) (hM : M ≤ p ^ k) :
    (restrict D hN hM).length = (RankProductProgram.code D k).length := rfl

@[simp] theorem restrict_arithmeticCount (D : Decomposition s p rank) {k N M : ℕ}
    (hN : N ≤ s ^ k) (hM : M ≤ p ^ k) :
    (restrict D hN hM).arithmeticCount = (RankProductProgram.code D k).arithmeticCount :=
  restrictThree_arithmeticCount D hN hM hN

@[simp] theorem restrict_nonlinearCount (D : Decomposition s p rank) {k N M : ℕ}
    (hN : N ≤ s ^ k) (hM : M ≤ p ^ k) :
    (restrict D hN hM).nonlinearCount = (RankProductProgram.code D k).nonlinearCount :=
  restrictThree_nonlinearCount D hN hM hN

@[simp] theorem restrict_depth (D : Decomposition s p rank) {k N M : ℕ}
    (hN : N ≤ s ^ k) (hM : M ≤ p ^ k) :
    (restrict D hN hM).program.depth = (RankProductProgram.code D k).program.depth :=
  restrictThree_depth D hN hM hN

theorem restrict_divisionFree (D : Decomposition s p rank) {k N M : ℕ}
    (hN : N ≤ s ^ k) (hM : M ≤ p ^ k) : (restrict D hN hM).DivisionFree :=
  restrictThree_divisionFree D hN hM hN

theorem powerShape (hs : 1 < s) {a : ℝ} (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ (p : ℝ)) (N : ℕ) :
    N ≤ s ^ (Nat.log s N + 1) ∧ ⌈(N : ℝ) ^ a⌉₊ ≤ p ^ (Nat.log s N + 1) := by
  have hN := (Nat.lt_pow_succ_log_self hs N).le
  refine ⟨hN, Nat.ceil_le.mpr ?_⟩
  have hs' : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hN' : (N : ℝ) ≤ (s : ℝ) ^ (Nat.log s N + 1) := by exact_mod_cast hN
  calc
    (N : ℝ) ^ a ≤ ((s : ℝ) ^ (Nat.log s N + 1)) ^ a :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hN' ha
    _ = ((s : ℝ) ^ a) ^ (Nat.log s N + 1) := (Real.rpow_pow_comm hs' _ _).symm
    _ ≤ (p : ℝ) ^ (Nat.log s N + 1) := pow_le_pow_left₀ (Real.rpow_nonneg hs' _) hp _
    _ = _ := by rw [Nat.cast_pow]

/-- The rectangular program at input size `N`, with no extra arithmetic
for padding or output selection. -/
def code (D : Decomposition s p rank) (hs : 1 < s) {a : ℝ}
    (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ (p : ℝ)) (N : ℕ) :
    Code (Input N ⌈(N : ℝ) ^ a⌉₊) (Output N) :=
  restrict D (powerShape hs ha hp N).1 (powerShape hs ha hp N).2

theorem code_correct (D : Decomposition s p rank) (hs : 1 < s) {a : ℝ}
    (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ (p : ℝ)) (N : ℕ)
    (input : Input N ⌈(N : ℝ) ^ a⌉₊ → ℝ) (i j : Fin N) :
    (code D hs ha hp N).value input (i, j) = (leftMatrix input * rightMatrix input) i j :=
  restrict_correct D _ _ input i j

theorem code_divisionFree (D : Decomposition s p rank) (hs : 1 < s) {a : ℝ}
    (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ (p : ℝ)) (N : ℕ) :
    (code D hs ha hp N).DivisionFree := restrict_divisionFree D _ _

theorem code_arithmeticCount_le (D : Decomposition s p rank) (hs : 1 < s) {a : ℝ}
    (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ (p : ℝ)) (N : ℕ) :
    (code D hs ha hp N).arithmeticCount ≤
      RankProductProgram.workBound (Fin s) (Fin p) (Fin s) (Fin rank) (Nat.log s N + 1) := by
  simpa only [code, restrict_arithmeticCount] using
    RankProductProgram.code_arithmeticCount_le D (Nat.log s N + 1)

theorem code_depth_le (D : Decomposition s p rank) (hs : 1 < s) {a : ℝ}
    (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ (p : ℝ)) (N : ℕ) :
    (code D hs ha hp N).program.depth ≤
      1 + (Nat.log s N + 1) * RankProductProgram.stepDepth (Fin s) (Fin p) (Fin s) (Fin rank) := by
  simpa only [code, restrict_depth] using RankProductProgram.code_depth_le D (Nat.log s N + 1)

theorem code_arithmeticCount_le_rank_power (D : Decomposition s p rank) (hs : 1 < s) {a : ℝ}
    (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ (p : ℝ)) (hsp : s * p ≤ rank) (hss : s * s ≤ rank) (N : ℕ) :
    (code D hs ha hp N).arithmeticCount ≤
      (1 + 3 * (Nat.log s N + 1) * (s * p + p * s + s * s)) * rank ^ (Nat.log s N + 1) := by
  have hLeft : Fintype.card (Fin s × Fin p) ≤ Fintype.card (Fin rank) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using hsp
  have hRight : Fintype.card (Fin p × Fin s) ≤ Fintype.card (Fin rank) := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm p s] using hsp
  have hOutput : Fintype.card (Fin s × Fin s) ≤ Fintype.card (Fin rank) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using hss
  simpa only [code, restrict_arithmeticCount, RankProductProgram.pairCardSum,
    Fintype.card_prod, Fintype.card_fin] using
    RankProductProgram.code_arithmeticCount_le_rank_power D hLeft hRight hOutput (Nat.log s N + 1)

/-- Package the padded construction as a division-free arithmetic program
with its original rank-power work and depth bounds. -/
theorem exists_program (D : Decomposition s p rank) (hs : 1 < s) {a : ℝ}
    (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ (p : ℝ)) (N : ℕ) :
    ∃ (n : ℕ) (P : Program (Input N ⌈(N : ℝ) ^ a⌉₊) n) (out : Output N → Fin n),
      P.DivisionFree ∧
      P.arithmeticCount ≤ RankProductProgram.workBound (Fin s) (Fin p) (Fin s) (Fin rank) (Nat.log s N + 1) ∧
      P.depth ≤ 1 + (Nat.log s N + 1) * RankProductProgram.stepDepth (Fin s) (Fin p) (Fin s) (Fin rank) ∧
      ∀ input i j, P.eval input (out (i, j)) = (leftMatrix input * rightMatrix input) i j := by
  let c := code D hs ha hp N
  exact ⟨c.length, c.program, c.port, code_divisionFree D hs ha hp N, code_arithmeticCount_le D hs ha hp N,
    code_depth_le D hs ha hp N, code_correct D hs ha hp N⟩

end MatrixComplexity.DeltaRule.RectangularRankPowerProgram
