import MatrixComplexityLean.PreprocessedGenericKeys
import MatrixComplexityLean.PreprocessedScoreWronskianSystem
import MatrixComplexityLean.PreprocessedSpecialization
import Mathlib.Data.Matrix.Basis

/-! Score recovery on an actual first-coordinate query line. -/

namespace MatrixComplexity.PreprocessedAttention

open Matrix Set
open scoped Matrix

noncomputable section

variable {b d n : ℕ}

def keyMatrix (keys : KeySpace (n + 1) d) : Matrix (Fin (n + 1)) (Fin (d + 1)) ℝ :=
  fun i j => keys (i, j)

def firstQueryLine (Q : Matrix (Fin b) (Fin (d + 1)) ℝ) (i : Fin b) (t : ℝ) :=
  Q + t • Matrix.single i 0 1

def rowAmplitude (Q : Matrix (Fin b) (Fin (d + 1)) ℝ) (keys : KeySpace (n + 1) d)
    (i : Fin b) (j : Fin (n + 1)) := Real.exp ((Q * (keyMatrix keys)ᵀ) i j)

theorem queryLine_exponential_weight (Q : Matrix (Fin b) (Fin (d + 1)) ℝ)
    (keys : KeySpace (n + 1) d) (i : Fin b) (j : Fin (n + 1)) (t : ℝ) :
    Real.exp ((firstQueryLine Q i t * (keyMatrix keys)ᵀ) i j) =
      lineScoreWeight (firstKeyFrequency keys) (rowAmplitude Q keys i) t j := by
  have hscore : (firstQueryLine Q i t * (keyMatrix keys)ᵀ) i j =
      (Q * (keyMatrix keys)ᵀ) i j + firstKeyFrequency keys j * t := by
    simp only [firstQueryLine, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.single_mul_apply_same, one_mul, Matrix.transpose_apply, keyMatrix,
      firstKeyFrequency]
    ring
  rw [hscore, Real.exp_add]
  rfl

theorem queryLine_readout_eq (Q : Matrix (Fin b) (Fin (d + 1)) ℝ)
    (keys : KeySpace (n + 1) d) (values : Fin (n + 1) → ℝ) (i : Fin b) :
    (fun t => exactBatchedAttention (firstQueryLine Q i t) (keyMatrix keys) values i) =
      lineScoreReadout (firstKeyFrequency keys) (rowAmplitude Q keys i) values := by
  funext t
  change normalizedValue (fun j => Real.exp ((firstQueryLine Q i t * (keyMatrix keys)ᵀ) i j)) values = _
  rw [normalizedValue_eq_ratio]
  simp_rw [queryLine_exponential_weight]
  unfold lineScoreReadout
  simp only [mul_comm]

/-- On every nonempty open interval of the actual query line, the
derivatives of the exact attention scalar give a nonsingular tail system
for the score exponentials. -/
theorem exists_queryLine_scoreRecoverySystem (Q : Matrix (Fin b) (Fin (d + 1)) ℝ)
    (keys : KeySpace (n + 1) d) (values : Fin (n + 1) → ℝ) (i : Fin b)
    (hkeys : GenericPreprocessedKeys keys) (hv : ∃ j k, values j ≠ values k)
    {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ t ∈ U,
      let f := fun u => exactBatchedAttention (firstQueryLine Q i u) (keyMatrix keys) values i
      let M : Matrix (Fin n) (Fin (n + 1)) ℝ :=
        fun r j => derivativeCoefficient f (values j) (firstKeyFrequency keys j) r.val t
      let x := fun j => Real.exp ((firstQueryLine Q i t * (keyMatrix keys)ᵀ) i j)
      (M.submatrix id Fin.succ).det ≠ 0 ∧ M.mulVec x = 0 ∧ 0 < x 0 := by
  have ha (j : Fin (n + 1)) : 0 < rowAmplitude Q keys i j := Real.exp_pos _
  obtain ⟨t, ht, hdet⟩ := exists_nonsingular_scoreDerivativeTail (firstKeyFrequency keys)
    (rowAmplitude Q keys i) values hU hne ha hv hkeys.2
  refine ⟨t, ht, ?_⟩
  dsimp only
  rw [queryLine_readout_eq]
  constructor
  · exact hdet
  constructor
  · have hw : (fun j => Real.exp ((firstQueryLine Q i t * (keyMatrix keys)ᵀ) i j)) =
        lineScoreWeight (firstKeyFrequency keys) (rowAmplitude Q keys i) t :=
      funext (fun j => queryLine_exponential_weight Q keys i j t)
    rw [hw]
    exact scoreDerivativeMatrix_mulVec_zero (firstKeyFrequency keys) (rowAmplitude Q keys i) values ha t
  · exact Real.exp_pos _

end

end MatrixComplexity.PreprocessedAttention
