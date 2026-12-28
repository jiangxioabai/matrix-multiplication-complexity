import MatrixComplexityLean.ArithmeticCircuits
import MatrixComplexityLean.CircuitLowerBounds
import MatrixComplexityLean.Papers
import MatrixComplexityLean.VerificationReverseCompiler

/-!
# Cached keys and reference-normalized softmax

Specializing the right input of a division-free program fixes those
loads to constants. This keeps the same register indices and charged
arithmetic operations. With one key chosen as reference, the online
matrix product needs only the remaining score differences.
-/

namespace MatrixComplexity.PreprocessedAttention

open MatrixComplexity.MatrixProductVerification.AnalyticRank
open scoped BigOperators Matrix

noncomputable section

section Specialization

variable {I J : Type*}

def specializeRightGate {n : ℕ} (cached : J → ℝ) :
    ArithmeticCircuits.Gate ℝ I J n → Gate I n
  | .constant c => .constant c
  | .left i => .input i
  | .right j => .constant (cached j)
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .mul a b => .binary Binary.mul a b

/-- The register index of every source gate is unchanged. -/
def specializeRight {n : ℕ} (P : ArithmeticCircuits.Program ℝ I J n) (cached : J → ℝ) : Program I n :=
  match P with
  | .empty => .empty
  | .push prev gate => .push (specializeRight prev cached) (specializeRightGate cached gate)

theorem specializeRight_eval {n : ℕ} (P : ArithmeticCircuits.Program ℝ I J n) (cached : J → ℝ) (input : I → ℝ) :
    (specializeRight P cached).eval input = P.eval (RingHom.id ℝ) input cached := by
  induction P with
  | empty => rfl
  | push prev gate ih =>
    funext register
    refine Fin.cases ?_ (fun r => ?_) register
    · change (specializeRightGate cached gate).runWith id input (· + ·) (· - ·) Unary.value Binary.value
        ((specializeRight prev cached).eval input) =
          gate.runWith (RingHom.id ℝ) input cached (· + ·) (· - ·) (· * ·)
            (prev.eval (RingHom.id ℝ) input cached)
      rw [ih]
      cases gate <;> rfl
    · exact congrFun ih r

/-- Source arithmetic cost counts internal gates. Input and constant
loads are free, exactly as in the target straight-line model. -/
theorem specializeRight_arithmeticCount {n : ℕ} (P : ArithmeticCircuits.Program ℝ I J n) (cached : J → ℝ) :
    (specializeRight P cached).arithmeticCount = P.arithmeticCost := by
  induction P with
  | empty => rfl
  | push prev gate ih =>
    cases gate <;> simp [specializeRight, specializeRightGate, Program.arithmeticCount, Gate.arithmeticCost,
      ArithmeticCircuits.Program.arithmeticCost, ArithmeticCircuits.Gate.arithmeticCost, ih]

theorem specializeRight_nonlinearCount {n : ℕ} (P : ArithmeticCircuits.Program ℝ I J n) (cached : J → ℝ) :
    (specializeRight P cached).nonlinearCount = P.multiplications := by
  induction P with
  | empty => rfl
  | push prev gate ih =>
    cases gate <;> simp [specializeRight, specializeRightGate, Program.nonlinearCount, Gate.nonlinearCost,
      ArithmeticCircuits.Program.multiplications, ih]

theorem specializeRight_regularAt {n : ℕ} (P : ArithmeticCircuits.Program ℝ I J n)
    (cached : J → ℝ) (input : I → ℝ) : (specializeRight P cached).StandardRegularAt input := by
  induction P with
  | empty => trivial
  | push prev gate ih =>
    cases gate <;> simp [specializeRight, specializeRightGate, Program.StandardRegularAt, ih]

/-- Selecting the existing result ports still returns matrix
multiplication after the cached matrix is fixed. -/
theorem specializeRight_matrixProduct {b d n s : ℕ} (P : ArithmeticCircuits.MatrixProgram ℝ b d n s)
    (out : Fin b → Fin n → Fin s)
    (hP : ∀ (A : Matrix (Fin b) (Fin d) ℝ) (B : Matrix (Fin d) (Fin n) ℝ) i j,
      P.eval (RingHom.id ℝ) (fun p => A p.1 p.2) (fun p => B p.1 p.2) (out i j) = (A * B) i j)
    (A : Matrix (Fin b) (Fin d) ℝ) (cached : Matrix (Fin d) (Fin n) ℝ) (i : Fin b) (j : Fin n) :
    (specializeRight P (fun p => cached p.1 p.2)).eval (fun p => A p.1 p.2) (out i j) = (A * cached) i j := by
  rw [specializeRight_eval]
  exact hP A cached i j

end Specialization

section ReferenceSoftmax

/-- Transposed key differences, with key zero chosen as the reference. -/
def referenceKeyDifferences {d n : ℕ} (keys : Matrix (Fin (n + 1)) (Fin d) ℝ) :
    Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun u j => keys j.succ u - keys 0 u

theorem referenceKeyDifferences_scores {b d n : ℕ} (Q : Matrix (Fin b) (Fin d) ℝ)
    (keys : Matrix (Fin (n + 1)) (Fin d) ℝ) (i : Fin b) (j : Fin n) :
    (Q * referenceKeyDifferences keys) i j = (Q * keysᵀ) i j.succ - (Q * keysᵀ) i 0 := by
  simp only [Matrix.mul_apply, referenceKeyDifferences, Matrix.of_apply, Matrix.transpose_apply, mul_sub,
    Finset.sum_sub_distrib]

/-- Evaluating the reference score contributes exactly one to the
denominator and the reference value to the numerator. -/
def referenceReadout {n : ℕ} (shifted : Fin n → ℝ) (values : Fin (n + 1) → ℝ) : ℝ :=
  (values 0 + ∑ j, Real.exp (shifted j) * values j.succ) /
    (1 + ∑ j, Real.exp (shifted j))

theorem referenceReadout_denominator_pos {n : ℕ} (shifted : Fin n → ℝ) :
    0 < 1 + ∑ j, Real.exp (shifted j) :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun j _ => (Real.exp_pos (shifted j)).le))

theorem normalizedValue_eq_ratio {n : ℕ} (weight values : Fin n → ℝ) :
    normalizedValue weight values = (∑ j, weight j * values j) / ∑ j, weight j := by
  rw [normalizedValue, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  unfold normalizeWeights
  rw [div_mul_eq_mul_div]

/-- Equation (12) holds for every score vector and every value vector. -/
theorem referenceReadout_correct {n : ℕ} (scores values : Fin (n + 1) → ℝ) :
    referenceReadout (fun j => scores j.succ - scores 0) values =
      normalizedValue (fun j => Real.exp (scores j)) values := by
  let relative := fun j => scores j - scores 0
  have hadd : (fun j => relative j + scores 0) = scores := by
    funext j
    dsimp [relative]
    ring
  have hw (j : Fin (n + 1)) :
      normalizeWeights (fun u => Real.exp (scores u)) j =
        normalizeWeights (fun u => Real.exp (relative u)) j := by
    change AttentionPrecision.softmaxWeight scores j = AttentionPrecision.softmaxWeight relative j
    simpa only [hadd] using AttentionPrecision.softmaxWeight_add_const relative j (scores 0)
  have hv : normalizedValue (fun u => Real.exp (scores u)) values =
      normalizedValue (fun u => Real.exp (relative u)) values := by
    unfold normalizedValue
    simp_rw [hw]
  rw [hv, normalizedValue_eq_ratio, referenceReadout, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [relative]

def exactBatchedAttention {b d n : ℕ} (Q : Matrix (Fin b) (Fin d) ℝ)
    (keys : Matrix (Fin (n + 1)) (Fin d) ℝ) (values : Fin (n + 1) → ℝ) : Fin b → ℝ :=
  fun i => normalizedValue (fun j => Real.exp ((Q * keysᵀ) i j)) values

/-- The specialization of the cached key-difference product followed
by the reference readout gives each exact batched attention output. -/
theorem batched_referenceReadout_correct {b d n : ℕ} (Q : Matrix (Fin b) (Fin d) ℝ)
    (keys : Matrix (Fin (n + 1)) (Fin d) ℝ) (values : Fin (n + 1) → ℝ) (i : Fin b) :
    referenceReadout (fun j => (Q * referenceKeyDifferences keys) i j) values =
      exactBatchedAttention Q keys values i := by
  simp_rw [referenceKeyDifferences_scores]
  exact referenceReadout_correct (fun j => (Q * keysᵀ) i j) values

end ReferenceSoftmax

end

end MatrixComplexity.PreprocessedAttention
