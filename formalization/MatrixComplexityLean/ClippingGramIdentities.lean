import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gram identities used in per-example clipping

Stacking gives the plain aggregate as one matrix product. For the clipped
aggregate, the Frobenius norm can be read from the two smaller Gram matrices
when the number of tokens is below the feature width.
-/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping

open scoped Matrix

def frobeniusPair {I J : Type*} [Fintype I] [Fintype J]
    (G H : Matrix I J ℝ) : ℝ := ∑ i, ∑ j, G i j * H i j

def frobeniusSq {I J : Type*} [Fintype I] [Fintype J] (G : Matrix I J ℝ) : ℝ :=
  ∑ i, ∑ j, (G i j) ^ 2

theorem frobeniusSq_nonneg {I J : Type*} [Fintype I] [Fintype J] (G : Matrix I J ℝ) :
    0 ≤ frobeniusSq G :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (G i j)

private theorem frobeniusPair_eq_trace {I J : Type*} [Fintype I] [Fintype J]
    (G H : Matrix I J ℝ) : frobeniusPair G H = Matrix.trace (G * Hᵀ) := by
  simp only [frobeniusPair, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

private theorem frobeniusSq_eq_trace {I J : Type*} [Fintype I] [Fintype J] (G : Matrix I J ℝ) :
    frobeniusSq G = Matrix.trace (G * Gᵀ) := by
  simpa only [frobeniusSq, frobeniusPair, pow_two] using frobeniusPair_eq_trace G G

/-- The squared norm of the example gradient can be computed without forming
it, using matrices on the token coordinates. -/
theorem frobeniusSq_transpose_mul {T I J : Type*} [Fintype T] [Fintype I] [Fintype J]
    (X : Matrix T I ℝ) (D : Matrix T J ℝ) :
    frobeniusSq (Xᵀ * D) = frobeniusPair (X * Xᵀ) (D * Dᵀ) := by
  simp only [frobeniusSq_eq_trace, frobeniusPair_eq_trace, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  calc
    Matrix.trace ((Xᵀ * D) * (Dᵀ * X)) = Matrix.trace (Xᵀ * ((D * Dᵀ) * X)) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace (((D * Dᵀ) * X) * Xᵀ) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((D * Dᵀ) * (X * Xᵀ)) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace ((X * Xᵀ) * (D * Dᵀ)) := Matrix.trace_mul_comm _ _

def stackedExamples {B T I : Type*} (X : B → Matrix T I ℝ) : Matrix (B × T) I ℝ :=
  fun p j => X p.1 p.2 j

/-- Stacking the token rows of all examples turns the plain aggregate into
one product with combined example and token inner index. -/
theorem stackedExamples_transpose_mul {B T I J : Type*} [Fintype B] [Fintype T]
    (X : B → Matrix T I ℝ) (D : B → Matrix T J ℝ) :
    (stackedExamples X)ᵀ * stackedExamples D = ∑ i, (X i)ᵀ * D i := by
  ext a b
  simp only [stackedExamples, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]

def markerBlock (u : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.diagonal (fun b => if b then u else 2)

def markedGradient {I J : Type*} (u : ℝ) (H : Matrix I J ℝ) :
    Matrix (Bool ⊕ I) (Bool ⊕ J) ℝ := Matrix.fromBlocks (markerBlock u) 0 0 H

theorem markedGradient_norm_sq {I J : Type*} [Fintype I] [Fintype J]
    (u : ℝ) (H : Matrix I J ℝ) : frobeniusSq (markedGradient u H) = 4 + u ^ 2 + frobeniusSq H := by
  have hmarker : frobeniusSq (markerBlock u) = 4 + u ^ 2 := by
    simp [frobeniusSq, Fintype.sum_bool, markerBlock, Matrix.diagonal_apply] <;> ring
  unfold frobeniusSq markedGradient
  simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero, zero_add, add_zero]
  change frobeniusSq (markerBlock u) + frobeniusSq H = _
  rw [hmarker]
  rfl

def clippingScale (q : ℝ) : ℝ := (max 1 (Real.sqrt q))⁻¹

def clippedMatrix {I J : Type*} [Fintype I] [Fintype J] (G : Matrix I J ℝ) : Matrix I J ℝ :=
  clippingScale (frobeniusSq G) • G

theorem clippedMatrix_eq_self {I J : Type*} [Fintype I] [Fintype J] {G : Matrix I J ℝ}
    (hG : frobeniusSq G ≤ 1) : clippedMatrix G = G := by
  have hs : Real.sqrt (frobeniusSq G) ≤ 1 := by simpa using Real.sqrt_le_sqrt hG
  simp [clippedMatrix, clippingScale, max_eq_left hs]

variable {B T I J : Type*} [Fintype B] [Fintype T] [Fintype I] [Fintype J]

/-- On the region where every example lies below the clipping threshold,
the batch output equals the plain stacked product. -/
theorem clippedBatch_eq_stacked_of_small (X : B → Matrix T I ℝ) (D : B → Matrix T J ℝ)
    (hsmall : ∀ e, frobeniusSq ((X e)ᵀ * D e) ≤ 1) :
    (∑ e, clippedMatrix ((X e)ᵀ * D e)) = (stackedExamples X)ᵀ * stackedExamples D := by
  rw [stackedExamples_transpose_mul]
  apply Finset.sum_congr rfl
  intro e _
  exact clippedMatrix_eq_self (hsmall e)

/-- The short-token algorithm computes the scalar weights from the small
Gram matrices, scales the backpropagated rows and multiplies once. -/
theorem clippedBatch_eq_scaled_stacked (X : B → Matrix T I ℝ) (D : B → Matrix T J ℝ) :
    (∑ e, clippedMatrix ((X e)ᵀ * D e)) =
      (stackedExamples X)ᵀ * stackedExamples
        (fun e => clippingScale (frobeniusPair (X e * (X e)ᵀ) (D e * (D e)ᵀ)) • D e) := by
  rw [stackedExamples_transpose_mul]
  apply Finset.sum_congr rfl
  intro e _
  rw [clippedMatrix, frobeniusSq_transpose_mul, Matrix.mul_smul]

def markedScalar {I J : Type*} [Fintype I] [Fintype J] (u : ℝ) (H : Matrix I J ℝ) : ℝ :=
  2 / Real.sqrt (4 + u ^ 2 + frobeniusSq H)

/-- The constant marker ensures strict clipping and makes its returned
entry depend on the example only through the squared norm. -/
theorem markedGradient_clipped_entry {I J : Type*} [Fintype I] [Fintype J]
    (u : ℝ) (H : Matrix I J ℝ) :
    clippedMatrix (markedGradient u H) (.inl false) (.inl false) = markedScalar u H := by
  have hq : 4 ≤ 4 + u ^ 2 + frobeniusSq H := by linarith [sq_nonneg u, frobeniusSq_nonneg H]
  have hs : 1 ≤ Real.sqrt (4 + u ^ 2 + frobeniusSq H) := by
    have htwo := Real.sqrt_le_sqrt hq
    have hfour : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  rw [clippedMatrix, markedGradient_norm_sq]
  simp [clippingScale, max_eq_right hs, markedGradient,
    markerBlock, markedScalar, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

end MatrixComplexity.PerExampleGradientClipping
