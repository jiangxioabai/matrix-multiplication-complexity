import MatrixComplexityLean.ClippingBatchDerivative
import MatrixComplexityLean.ClippingRatioProgram

/-!
# Cancellation for the shared reverse program's actual output
-/

namespace MatrixComplexity.PerExampleGradientClipping

variable {E I J : Type*} [Fintype E] [DecidableEq E] [Fintype I] [Fintype J]

theorem markedScalar_pos (u : ℝ) (H : Matrix I J ℝ) : 0 < markedScalar u H := by
  unfold markedScalar
  apply div_pos (by norm_num) (Real.sqrt_pos.2 ?_)
  linarith [sq_nonneg u, frobeniusSq_nonneg H]

theorem markedBatchScalar_pos (u : E → ℝ) (H : E → Matrix I J ℝ) (e : E) :
    0 < markedBatchScalar u H := by
  unfold markedBatchScalar
  exact (markedScalar_pos (u e) (H e)).trans_le
    (Finset.single_le_sum (fun j _ => (markedScalar_pos (u j) (H j)).le) (Finset.mem_univ e))

theorem markedBatchScalar_half_square_derivative_ratio (u : E → ℝ) (H : E → Matrix I J ℝ)
    (e : E) (hu : 0 < u e) (D : Matrix I J ℝ) :
    let fu := fun t : ℝ => markedBatchScalar (Function.update u e (u e + t)) H
    let fz := fun t : ℝ => markedBatchScalar u (Function.update H e (H e + t • D))
    deriv (fun t => fu t ^ 2 / 2) 0 ≠ 0 ∧
      (u e * deriv (fun t => fz t ^ 2 / 2) 0) / deriv (fun t => fu t ^ 2 / 2) 0 =
        frobeniusPair (H e) D := by
  dsimp only
  have hz := hasDerivAt_markedBatchScalar_matrix u H e D
  have haux := hasDerivAt_markedBatchScalar_auxiliary u H e
  have hne := (markedBatchScalar_pos u H e).ne'
  have hrate := markedScalar_auxiliary_deriv_ne_zero hu (H e)
  have hvalU : markedBatchScalar (Function.update u e (u e + 0)) H = markedBatchScalar u H := by simp
  have hvalZ : markedBatchScalar u (Function.update H e (H e + (0 : ℝ) • D)) = markedBatchScalar u H := by simp
  constructor
  · rw [deriv_half_square haux]
    exact mul_ne_zero (hvalU.symm ▸ hne) hrate
  · refine (half_square_ratio_eq hz haux (hvalZ.trans hvalU.symm) (hvalU.symm ▸ hne) hrate).trans ?_
    exact markedScalar_derivative_ratio hu (H e) D

end MatrixComplexity.PerExampleGradientClipping
