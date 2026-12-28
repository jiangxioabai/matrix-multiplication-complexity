import MatrixComplexityLean.ClippingDerivativeRatio

/-!
# The two hard marked examples for the clipping lower bound

The token and feature indices are disjoint sums. The two marker entries
and the main block are produced by actual features and backpropagated
derivatives. The wide block is rectangular before zero padding.
-/

namespace MatrixComplexity.PerExampleGradientClipping

open scoped Matrix

variable {T I J K : Type*}

def markerFeatures (X : Matrix T I ℝ) : Matrix (Bool ⊕ T) (Bool ⊕ I) ℝ :=
  Matrix.fromBlocks 1 0 0 X

def markerBackprop (u : ℝ) (D : Matrix T J ℝ) : Matrix (Bool ⊕ T) (Bool ⊕ J) ℝ :=
  Matrix.fromBlocks (markerBlock u) 0 0 D

theorem markerFeatures_transpose_mul [Fintype T] (u : ℝ)
    (X : Matrix T I ℝ) (D : Matrix T J ℝ) :
    (markerFeatures X)ᵀ * markerBackprop u D = markedGradient u (Xᵀ * D) := by
  simp only [markerFeatures, markerBackprop, markedGradient, Matrix.fromBlocks_transpose,
    Matrix.transpose_one, Matrix.transpose_zero, Matrix.fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.one_mul, zero_add, add_zero]

variable [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

/-- When token rows are abundant, the main block is `A * B + Z`. -/
theorem tall_marked_product (u : ℝ) (A : Matrix I K ℝ) (B : Matrix K I ℝ) (Z : Matrix I I ℝ) :
    (markerFeatures (Matrix.fromCols A 1)ᵀ)ᵀ * markerBackprop u (Matrix.fromRows B Z) =
      markedGradient u (A * B + Z) := by
  rw [markerFeatures_transpose_mul, Matrix.transpose_transpose, Matrix.fromCols_mul_fromRows,
    Matrix.one_mul]

/-- When the feature width is larger than the token budget, the main
block is `Aᵀ + B * Z` before padding the columns. -/
theorem wide_marked_product (u : ℝ) (A : Matrix I K ℝ) (B : Matrix K I ℝ) (Z : Matrix I I ℝ) :
    (markerFeatures (Matrix.fromRows A Bᵀ))ᵀ * markerBackprop u (Matrix.fromRows 1 Z) =
      markedGradient u (Aᵀ + B * Z) := by
  rw [markerFeatures_transpose_mul, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows,
    Matrix.transpose_transpose, Matrix.mul_one]

theorem tall_derivative_recovers_product {u : ℝ} (hu : 0 < u)
    (A : Matrix I K ℝ) (B : Matrix K I ℝ) (Z : Matrix I I ℝ) (i j : I) :
    (u * deriv (fun t : ℝ => markedScalar u (A * B + (Z + t • Matrix.single i j 1))) 0) /
        deriv (fun t : ℝ => markedScalar (u + t) (A * B + Z)) 0 = (A * B + Z) i j := by
  simpa only [Matrix.one_mul, Matrix.transpose_one] using
    markedScalar_derivative_ratio_mul hu (A * B) (1 : Matrix I I ℝ) Z i j

theorem wide_derivative_recovers_product {u : ℝ} (hu : 0 < u)
    (A : Matrix I K ℝ) (B : Matrix K I ℝ) (Z : Matrix I I ℝ) (i j : I) :
    (u * deriv (fun t : ℝ => markedScalar u (Aᵀ + B * (Z + t • Matrix.single i j 1))) 0) /
        deriv (fun t : ℝ => markedScalar (u + t) (Aᵀ + B * Z)) 0 =
      ((A * B)ᵀ + (Bᵀ * B) * Z) i j := by
  rw [markedScalar_derivative_ratio_mul hu, Matrix.mul_add, Matrix.transpose_mul, Matrix.mul_assoc]

theorem tall_recovered_affine_slice (A P : Matrix I K ℝ) (B Q : Matrix K I ℝ)
    (Z : Matrix I I ℝ) (s t : ℝ) :
    (A + s • P) * (B + t • Q) + Z =
      (A * (B + t • Q) + Z) + s • (P * B + t • (P * Q)) := by
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, smul_add, smul_smul, mul_comm t s]
  abel

theorem wide_recovered_affine_slice (A P : Matrix I K ℝ) (B Q : Matrix K I ℝ)
    (Z : Matrix I I ℝ) (s t : ℝ) :
    (B + t • Q)ᵀ * ((A + s • P)ᵀ + (B + t • Q) * Z) =
      (B + t • Q)ᵀ * (Aᵀ + (B + t • Q) * Z) + s • ((P * B)ᵀ + t • (P * Q)ᵀ) := by
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul, smul_add, smul_smul]

  abel

/-- The four-term mixed difference of the recovered tall block is the
product of the two independent directions at all base points. -/
theorem tall_recovered_mixed_difference (A P : Matrix I K ℝ) (B Q : Matrix K I ℝ)
    (Z : Matrix I I ℝ) (s t : ℝ) :
    ((A + s • P) * (B + t • Q) + Z) - ((A + s • P) * B + Z) -
        (A * (B + t • Q) + Z) + (A * B + Z) = (s * t) • (P * Q) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, mul_comm t s]
  abel

/-- In the wide block the quadratic term only depends on the second
matrix, so it cancels from the mixed difference. -/
theorem wide_recovered_mixed_difference (A P : Matrix I K ℝ) (B Q : Matrix K I ℝ)
    (Z : Matrix I I ℝ) (s t : ℝ) :
    ((B + t • Q)ᵀ * ((A + s • P)ᵀ + (B + t • Q) * Z)) -
      (Bᵀ * ((A + s • P)ᵀ + B * Z)) -
      ((B + t • Q)ᵀ * (Aᵀ + (B + t • Q) * Z)) + (Bᵀ * (Aᵀ + B * Z)) =
    (s * t) • (P * Q)ᵀ := by
  simp only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_smul, Matrix.mul_add,
    Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, mul_comm t s]

  abel

theorem tall_dimension_budget {tokens features : ℕ} (h : features ≤ tokens) (hf : 4 ≤ features) :
    tokens / 4 + features / 4 + 2 ≤ tokens ∧ features / 4 + 2 ≤ features := by omega

theorem wide_dimension_budget {tokens features : ℕ} (h : tokens ≤ features) (ht : 4 ≤ tokens) :
    2 * (tokens / 4) + 2 ≤ tokens ∧ features / 4 + 2 ≤ features ∧ tokens / 4 + 2 ≤ features := by omega

end MatrixComplexity.PerExampleGradientClipping
