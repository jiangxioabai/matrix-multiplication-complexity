import MatrixComplexityLean.ClippingBatchDerivative

/-!
# Hard instances with one token or one feature

These identities handle the zero dimension exponents where the large
rectangular hard instance does not fit.
-/

namespace MatrixComplexity.PerExampleGradientClipping

open scoped Matrix

noncomputable section

variable {E F T : Type*} [Fintype E] [Fintype F] [Fintype T]

def singleTokenFeatures (x : E × F → ℝ) (e : E) : Matrix Unit (Unit ⊕ F) ℝ :=
  fun _ j => Sum.elim (fun _ => 2) (fun f => x (e, f)) j

def singleTokenBackprop : Matrix Unit (Unit ⊕ F) ℝ :=
  fun _ => Sum.elim (fun _ => 1) (fun _ => 0)

private theorem singleTokenGradient_norm (x : E × F → ℝ) (e : E) :
    frobeniusSq ((singleTokenFeatures x e)ᵀ * singleTokenBackprop (F := F)) = 4 + ∑ f, (x (e, f)) ^ 2 := by
  simp [frobeniusSq, singleTokenFeatures, singleTokenBackprop, Matrix.mul_apply,
    Matrix.transpose_apply, Fintype.sum_sum_type]
  <;> ring

/-- Each example clips strictly. Its selected coordinate varies with all
of the free feature entries through the sum of their squares. -/
theorem singleToken_clippedEntry (x : E × F → ℝ) :
    (∑ e, clippedMatrix ((singleTokenFeatures x e)ᵀ * singleTokenBackprop (F := F))) (.inl ()) (.inl ()) =
      markedBatchScalar (fun _ : E => 0) (fun e (_ : Unit) f => x (e, f)) := by
  simp only [Matrix.sum_apply, markedBatchScalar]
  apply Finset.sum_congr rfl
  intro e _
  rw [clippedMatrix, Matrix.smul_apply, clippingScale, singleTokenGradient_norm]
  have hq : 4 ≤ (4 : ℝ) + ∑ f, (x (e, f)) ^ 2 := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun f _ => sq_nonneg (x (e, f))))
  have hs : 1 ≤ Real.sqrt (4 + ∑ f, (x (e, f)) ^ 2) := by
    have hfour : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [Real.sqrt_le_sqrt hq]
  rw [max_eq_right hs]
  simp [singleTokenFeatures, singleTokenBackprop, markedScalar, frobeniusSq,
    Matrix.mul_apply, Matrix.transpose_apply, div_eq_mul_inv, smul_eq_mul, mul_comm]

/-- With one feature and fixed backpropagated entries equal to one, the
clipped aggregate agrees with the sum of all free token entries as long
as each example sum has magnitude at most one. -/
theorem singleFeature_clippedEntry (x : E × T → ℝ)
    (hsmall : ∀ e, |∑ t, x (e, t)| ≤ 1) :
    (∑ e, clippedMatrix ((Matrix.of fun t (_ : Unit) => x (e, t))ᵀ *
      (Matrix.of fun (_ : T) (_ : Unit) => (1 : ℝ)))) () () = ∑ e, ∑ t, x (e, t) := by
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro e _
  have hG : (Matrix.of fun t (_ : Unit) => x (e, t))ᵀ * (Matrix.of fun (_ : T) (_ : Unit) => (1 : ℝ)) =
      Matrix.of fun (_ _ : Unit) => ∑ t, x (e, t) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hG, clippedMatrix_eq_self]
  · rfl
  simp only [frobeniusSq, Finset.univ_unique, Finset.sum_singleton, Matrix.of_apply]
  have h := abs_le.mp (hsmall e)
  have hn : 0 ≤ (1 - ∑ t, x (e, t)) * (1 + ∑ t, x (e, t)) :=
    mul_nonneg (sub_nonneg.mpr h.2) (by linarith [h.1])
  nlinarith

end

end MatrixComplexity.PerExampleGradientClipping
