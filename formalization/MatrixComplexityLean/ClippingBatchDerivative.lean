import MatrixComplexityLean.ClippingDerivativeRatio

/-!
# Extracting single-example derivatives from one batch scalar

The first entry of the sum of the clipped marked gradients is a sum of
marked scalars. A partial derivative in example `e` sees only that example.
-/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping

variable {E I J : Type*} [Fintype E] [DecidableEq E] [Fintype I] [Fintype J]

def markedBatchScalar (u : E → ℝ) (H : E → Matrix I J ℝ) : ℝ :=
  ∑ e, markedScalar (u e) (H e)

theorem markedBatchScalar_eq_clippedEntry (u : E → ℝ) (H : E → Matrix I J ℝ) :
    (∑ e, clippedMatrix (markedGradient (u e) (H e))) (.inl false) (.inl false) =
      markedBatchScalar u H := by
  simp only [Matrix.sum_apply, markedBatchScalar, markedGradient_clipped_entry]

private theorem hasDerivAt_sum_update {X : Type*} (f : E → X → ℝ) (z : E → X)
    (e : E) (path : ℝ → X) {d : ℝ} (h : HasDerivAt (fun t => f e (path t)) d 0) :
    HasDerivAt (fun t : ℝ => ∑ j, f j (Function.update z e (path t) j)) d 0 := by
  classical
  have hterm (j : E) : HasDerivAt (fun t : ℝ => f j (Function.update z e (path t) j))
      (if j = e then d else 0) 0 := by
    by_cases hj : j = e
    · subst j
      simpa using h
    · simpa [Function.update_of_ne hj, hj] using hasDerivAt_const (0 : ℝ) (f j (z j))
  simpa using (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j))

theorem hasDerivAt_markedBatchScalar_matrix (u : E → ℝ) (H : E → Matrix I J ℝ)
    (e : E) (D : Matrix I J ℝ) :
    HasDerivAt (fun t : ℝ => markedBatchScalar u (Function.update H e (H e + t • D)))
      (deriv (fun t : ℝ => markedScalar (u e) (H e + t • D)) 0) 0 := by
  unfold markedBatchScalar
  exact hasDerivAt_sum_update (fun j => markedScalar (u j)) H e _
    ((hasDerivAt_markedScalar_matrix (u e) (H e) D).differentiableAt.hasDerivAt)

theorem hasDerivAt_markedBatchScalar_auxiliary (u : E → ℝ) (H : E → Matrix I J ℝ) (e : E) :
    HasDerivAt (fun t : ℝ => markedBatchScalar (Function.update u e (u e + t)) H)
      (deriv (fun t : ℝ => markedScalar (u e + t) (H e)) 0) 0 := by
  unfold markedBatchScalar
  exact hasDerivAt_sum_update (fun j a => markedScalar a (H j)) u e _
    ((hasDerivAt_markedScalar_auxiliary (u e) (H e)).differentiableAt.hasDerivAt)

theorem markedBatchScalar_derivative_ratio (u : E → ℝ) (H : E → Matrix I J ℝ)
    (e : E) (hu : 0 < u e) (D : Matrix I J ℝ) :
    (u e * deriv (fun t : ℝ => markedBatchScalar u (Function.update H e (H e + t • D))) 0) /
      deriv (fun t : ℝ => markedBatchScalar (Function.update u e (u e + t)) H) 0 =
        frobeniusPair (H e) D := by
  rw [(hasDerivAt_markedBatchScalar_matrix u H e D).deriv,
    (hasDerivAt_markedBatchScalar_auxiliary u H e).deriv,
    markedScalar_derivative_ratio hu]

end MatrixComplexity.PerExampleGradientClipping
