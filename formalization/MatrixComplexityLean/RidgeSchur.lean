import MatrixComplexityLean.RidgeEvaluation
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Positive definite recursion and its six products -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]


open Matrix

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℝ} {B : Matrix I J ℝ} {C : Matrix J I ℝ} {D : Matrix J J ℝ}

def schur (A : Matrix I I ℝ) (B : Matrix I J ℝ) (C : Matrix J I ℝ) (D : Matrix J J ℝ) :=
  D - C * A⁻¹ * B

theorem first_positive (h : (fromBlocks A B C D).PosDef) : A.PosDef :=
  h.submatrix (show Function.Injective (Sum.inl : I → I ⊕ J) from Sum.inl_injective)

theorem schur_positive (h : (fromBlocks A B C D).PosDef) : (schur A B C D).PosDef := by
  let R := fromRows (-(A⁻¹ * B)) (1 : Matrix J J ℝ)
  have hr : Function.Injective R.mulVec := by
    intro x y he
    funext j
    have hh := congrFun he (Sum.inr j)
    simpa [R,fromRows_mulVec] using hh
  have hp := h.conjTranspose_mul_mul_same hr
  have ha := (isUnit_iff_isUnit_det _).mp (first_positive h).isUnit
  rw [Matrix.mul_assoc] at hp
  simp only [R,conjTranspose_eq_transpose_of_trivial,transpose_fromRows,fromBlocks_mul_fromRows,
    fromCols_mul_fromRows,Matrix.mul_neg,← Matrix.mul_assoc,mul_nonsing_inv _ ha,Matrix.one_mul,
    Matrix.mul_one,neg_add_cancel,Matrix.mul_zero,zero_add,transpose_one] at hp
  simpa [schur,sub_eq_neg_add] using hp

theorem schur_inverse (h : (fromBlocks A B C D).PosDef) :
    (fromBlocks A B C D)⁻¹ =
    fromBlocks (A⁻¹ + (A⁻¹ * B * (schur A B C D)⁻¹) * (C*A⁻¹))
      (-(A⁻¹ * B * (schur A B C D)⁻¹)) (-((schur A B C D)⁻¹ * (C*A⁻¹))) (schur A B C D)⁻¹ := by
  letI := (first_positive h).isUnit.invertible
  letI := h.isUnit.invertible
  have hu : IsUnit (D - C * ⅟A * B) := by
    rw [invOf_eq_nonsing_inv]
    exact (schur_positive h).isUnit
  letI := hu.invertible
  simpa only [schur,invOf_eq_nonsing_inv,Matrix.mul_assoc] using invOf_fromBlocks₁₁_eq A B C D

end MatrixComplexity.RidgePrediction
