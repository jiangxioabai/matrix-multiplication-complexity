import MatrixComplexityLean.PreprocessedSoftmaxCircuit
import MatrixComplexityLean.PreprocessedSpecialization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# The finite preprocessed attention upper bound

Specialize the right input of an actual division-free matrix program, then
append the reference-softmax program for each query row. Cached real
constants contribute no online gates.
-/

namespace MatrixComplexity.PreprocessedAttention

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
open scoped BigOperators

noncomputable section

/-- One specialized score computation shared by every row's output
program. Existing register indices are available as named ports. -/
def preprocessedScoreCode {b d n s : ℕ} (P : ArithmeticCircuits.MatrixProgram ℝ b d n s)
    (keys : Matrix (Fin (n + 1)) (Fin d) ℝ) : Code (Fin b × Fin d) (Fin s) :=
  Code.ofProgram (specializeRight P (fun p => referenceKeyDifferences keys p.1 p.2))

private def preprocessedRowTerms {b n s : ℕ} (out : Fin b → Fin n → Fin s) (values : Fin (n + 1) → ℝ)
    (i : Fin b) : List (Fin s × ℝ) :=
  List.ofFn fun j : Fin n => (out i j, values j.succ)

private theorem preprocessedRowTerms_length {b n s : ℕ} (out : Fin b → Fin n → Fin s)
    (values : Fin (n + 1) → ℝ) (i : Fin b) :
    (preprocessedRowTerms out values i).length = n := by
  simp [preprocessedRowTerms]

private theorem cachedRowReadout_ofFn {R : Type*} {n : ℕ} (value : R → ℝ) (read : Fin n → R)
    (values : Fin (n + 1) → ℝ) :
    cachedRowReadout value (values 0) (List.ofFn fun j : Fin n => (read j, values j.succ)) =
      referenceReadout (fun j => value (read j)) values := by
  simp only [cachedRowReadout, referenceReadout, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  have h : (∑ j : Fin n, values j.succ * Real.exp (value (read j))) =
      ∑ j : Fin n, Real.exp (value (read j)) * values j.succ :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [h]

/-- Compile the score program and every exact reference-softmax row.
The left ports are answers and the right ports are the intermediate
registers of the shared score computation. -/
def compilePreprocessedAttention {b d n s : ℕ} (P : ArithmeticCircuits.MatrixProgram ℝ b d n s)
    (out : Fin b → Fin n → Fin s) (keys : Matrix (Fin (n + 1)) (Fin d) ℝ) (values : Fin (n + 1) → ℝ) :
    Code (Fin b × Fin d) (Fin b ⊕ Fin s) :=
  finishCachedRows (preprocessedScoreCode P keys) (values 0) b (preprocessedRowTerms out values)

theorem compilePreprocessedAttention_spec {b d n s : ℕ}
    (P : ArithmeticCircuits.MatrixProgram ℝ b d n s) (out : Fin b → Fin n → Fin s)
    (hP : ∀ (A : Matrix (Fin b) (Fin d) ℝ) (B : Matrix (Fin d) (Fin n) ℝ) i j,
      P.eval (RingHom.id ℝ) (fun p => A p.1 p.2) (fun p => B p.1 p.2) (out i j) = (A * B) i j)
    (keys : Matrix (Fin (n + 1)) (Fin d) ℝ) (values : Fin (n + 1) → ℝ) :
    let C := compilePreprocessedAttention P out keys values
    C.arithmeticCount = P.arithmeticCost + 4 * b * n + b ∧
      C.nonlinearCount = P.multiplications + 2 * b * n + b ∧
      (∀ input, C.RegularAt input) ∧
      (∀ input r, C.value input (.inr r) = (preprocessedScoreCode P keys).value input r) ∧
      ∀ (Q : Matrix (Fin b) (Fin d) ℝ) i,
        C.value (fun p => Q p.1 p.2) (.inl i) = exactBatchedAttention Q keys values i := by
  let scores := preprocessedScoreCode P keys
  let terms := preprocessedRowTerms out values
  let C := compilePreprocessedAttention P out keys values
  have hlen (i : Fin b) : (terms i).length = n := preprocessedRowTerms_length out values i
  obtain ⟨hkeep, hvalue, hcost, hreg⟩ := finishCachedRows_spec scores (values 0) b n terms hlen
  have hn := finishCachedRows_nonlinearCount scores (values 0) b n terms hlen
  have hs (Q : Matrix (Fin b) (Fin d) ℝ) (i : Fin b) (j : Fin n) :
      scores.value (fun p => Q p.1 p.2) (out i j) = (Q * referenceKeyDifferences keys) i j :=
    specializeRight_matrixProduct P out hP Q (referenceKeyDifferences keys) i j
  refine ⟨?_, ?_, ?_, hkeep, ?_⟩
  · change C.arithmeticCount = _
    have hC : C.arithmeticCount = scores.arithmeticCount + b * (4 * n + 1) := hcost
    rw [hC]
    simp only [scores, preprocessedScoreCode, Code.arithmeticCount_ofProgram, specializeRight_arithmeticCount]
    ring
  · change C.nonlinearCount = _
    have hC : C.nonlinearCount = scores.nonlinearCount + b * (2 * n + 1) := hn
    rw [hC]
    simp only [scores, preprocessedScoreCode, Code.nonlinearCount_ofProgram, specializeRight_nonlinearCount]
    ring
  · intro input
    exact hreg input (specializeRight_regularAt P _ input)
  · intro Q i
    change C.value (fun p => Q p.1 p.2) (.inl i) = exactBatchedAttention Q keys values i
    have hC : C.value (fun p => Q p.1 p.2) (.inl i) =
        cachedRowReadout (scores.value (fun p => Q p.1 p.2)) (values 0) (terms i) :=
      hvalue _ i
    rw [hC]
    change cachedRowReadout (scores.value (fun p => Q p.1 p.2)) (values 0)
      (List.ofFn fun j : Fin n => (out i j, values j.succ)) = _
    rw [cachedRowReadout_ofFn]
    simp_rw [hs Q i]
    exact batched_referenceReadout_correct Q keys values i

/-- The finite upper bound in Theorem 2.2, with an explicit shared score
program. This applies to every cache and every list of values. -/
theorem exists_preprocessed_attention_program {b d n s : ℕ}
    (P : ArithmeticCircuits.MatrixProgram ℝ b d n s) (out : Fin b → Fin n → Fin s)
    (hP : ∀ (A : Matrix (Fin b) (Fin d) ℝ) (B : Matrix (Fin d) (Fin n) ℝ) i j,
      P.eval (RingHom.id ℝ) (fun p => A p.1 p.2) (fun p => B p.1 p.2) (out i j) = (A * B) i j)
    (keys : Matrix (Fin (n + 1)) (Fin d) ℝ) (values : Fin (n + 1) → ℝ) :
    ∃ C : Code (Fin b × Fin d) (Fin b),
      C.arithmeticCount = P.arithmeticCost + 4 * b * n + b ∧
      (∀ input, C.RegularAt input) ∧
      ∀ (Q : Matrix (Fin b) (Fin d) ℝ) i,
        C.value (fun p => Q p.1 p.2) i = exactBatchedAttention Q keys values i := by
  let C := compilePreprocessedAttention P out keys values
  obtain ⟨hcost, _, hreg, _, hvalue⟩ := compilePreprocessedAttention_spec P out hP keys values
  refine ⟨C.view Sum.inl, ?_, ?_, ?_⟩
  · exact hcost
  · exact hreg
  · exact hvalue

end

end MatrixComplexity.PreprocessedAttention
