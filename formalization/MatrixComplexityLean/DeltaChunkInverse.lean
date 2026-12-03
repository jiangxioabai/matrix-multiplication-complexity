import MatrixComplexityLean.DeltaChunkEquations
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Solving the Delta chunk system

The coefficient matrix is unit lower triangular. Its inverse can be
assembled from the inverses of its diagonal blocks with two matrix products.
-/

namespace MatrixComplexity.DeltaRule

open Matrix

variable {R I J : Type*} [CommRing R] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- The division-free block formula used in each recursive call. -/
def lowerBlockInverse (Ainv : Matrix I I R) (G : Matrix J I R) (Cinv : Matrix J J R) :
    Matrix (I ⊕ J) (I ⊕ J) R :=
  Matrix.fromBlocks Ainv 0 (-(Cinv * G * Ainv)) Cinv

theorem lowerBlockInverse_mul (A Ainv : Matrix I I R) (G : Matrix J I R)
    (C Cinv : Matrix J J R) (hA : Ainv * A = 1) (hC : Cinv * C = 1) :
    lowerBlockInverse Ainv G Cinv * Matrix.fromBlocks A 0 G C = 1 := by
  have hproduct : (Cinv * G * Ainv) * A = Cinv * G := by
    rw [Matrix.mul_assoc (Cinv * G) Ainv A, hA, Matrix.mul_one]
  have hcross : -(Cinv * G * Ainv) * A + Cinv * G = 0 := by
    rw [Matrix.neg_mul, hproduct, neg_add_cancel]
  simp only [lowerBlockInverse, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, add_zero, hA, hC, hcross, Matrix.fromBlocks_one]

theorem mul_lowerBlockInverse (A Ainv : Matrix I I R) (G : Matrix J I R)
    (C Cinv : Matrix J J R) (hA : A * Ainv = 1) (hC : C * Cinv = 1) :
    Matrix.fromBlocks A 0 G C * lowerBlockInverse Ainv G Cinv = 1 := by
  have hproduct : C * (Cinv * G * Ainv) = G * Ainv := by
    calc
      _ = (C * Cinv) * G * Ainv := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hC, Matrix.one_mul]
  have hcross : G * Ainv + C * -(Cinv * G * Ainv) = 0 := by
    rw [Matrix.mul_neg, hproduct, add_neg_cancel]
  simp only [lowerBlockInverse, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    zero_add, add_zero, hA, hC, hcross, Matrix.fromBlocks_one]

section Chunk

variable {D M : Type*} [Fintype D] {steps : ℕ} (C : Chunk R steps D M)

theorem Chunk.det_residualMatrix : C.residualMatrix.det = 1 := by
  have hlo : C.residualMatrix.IsLowerTriangular := fun _ _ h => C.residualMatrix_above h
  rw [Matrix.det_of_isLowerTriangular _ hlo]
  simp [C.residualMatrix_diagonal]

/-- The residuals can be computed by one multiplication with the inverse
of the coefficient matrix determined by the keys and gates. -/
theorem Chunk.residuals_eq_inverse (H : Matrix D M R) :
    C.residuals H = C.residualMatrix⁻¹ *
      (Matrix.diagonal C.gate * (C.values - C.keys * H)) := by
  have hu : IsUnit C.residualMatrix.det := by rw [C.det_residualMatrix]; exact isUnit_one
  rw [← C.residualMatrix_mul_residuals H, Matrix.nonsing_inv_mul_cancel_left _ _ hu]

end Chunk

end MatrixComplexity.DeltaRule
