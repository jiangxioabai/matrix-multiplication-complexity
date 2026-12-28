import MatrixComplexityLean.ClippingBatchDerivative

/-!
# Every effective entry of the added matrix influences the marked scalar

The first derivative may vanish at a chosen input. The sum of the squared
norms at two opposite perturbations still detects every nonzero direction.
-/

namespace MatrixComplexity.PerExampleGradientClipping

variable {I J : Type*} [Fintype I] [Fintype J]

theorem frobeniusSq_pos_of_ne_zero {D : Matrix I J ℝ} (hD : D ≠ 0) : 0 < frobeniusSq D := by
  have hex : ∃ i j, D i j ≠ 0 := by
    by_contra! hall
    exact hD (Matrix.ext fun i j => hall i j)
  obtain ⟨i, j, hij⟩ := hex
  refine (sq_pos_of_ne_zero hij).trans_le ?_
  unfold frobeniusSq
  exact (Finset.single_le_sum (fun j' _ => sq_nonneg (D i j')) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg (D i' j'))
      (Finset.mem_univ i))

theorem frobeniusSq_opposite_perturbations (H D : Matrix I J ℝ) (t : ℝ) :
    frobeniusSq (H + t • D) + frobeniusSq (H - t • D) =
      2 * frobeniusSq H + (2 * t ^ 2) * frobeniusSq D := by
  simp only [frobeniusSq, ← Finset.sum_add_distrib, Finset.mul_sum, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem markedScalar_eq_iff_norm_sq (u : ℝ) (H₁ H₂ : Matrix I J ℝ) :
    markedScalar u H₁ = markedScalar u H₂ ↔ frobeniusSq H₁ = frobeniusSq H₂ := by
  let q₁ := 4 + u ^ 2 + frobeniusSq H₁
  let q₂ := 4 + u ^ 2 + frobeniusSq H₂
  have hq₁ : 0 < q₁ := by dsimp [q₁]; linarith [sq_nonneg u, frobeniusSq_nonneg H₁]
  have hq₂ : 0 < q₂ := by dsimp [q₂]; linarith [sq_nonneg u, frobeniusSq_nonneg H₂]
  change (2 / Real.sqrt q₁ = 2 / Real.sqrt q₂) ↔ _
  constructor
  · intro heq
    have hs₁ := (Real.sqrt_pos.2 hq₁).ne'
    have hs₂ := (Real.sqrt_pos.2 hq₂).ne'
    have hs : Real.sqrt q₁ = Real.sqrt q₂ := by
      field_simp [hs₁, hs₂] at heq
      linarith
    have hq : q₁ = q₂ := by
      have hp := congrArg (fun r : ℝ => r ^ 2) hs
      simpa only [Real.sq_sqrt hq₁.le, Real.sq_sqrt hq₂.le] using hp
    dsimp [q₁, q₂] at hq
    linarith
  · intro h
    simp [q₁, q₂, h]

theorem markedScalar_opposite_perturbations (u : ℝ) (H D : Matrix I J ℝ) {t : ℝ}
    (ht : t ≠ 0) (hD : D ≠ 0) :
    markedScalar u (H + t • D) ≠ markedScalar u H ∨
      markedScalar u (H - t • D) ≠ markedScalar u H := by
  by_contra! h
  obtain ⟨hpos, hneg⟩ := h
  have hp := (markedScalar_eq_iff_norm_sq u _ _).mp hpos
  have hn := (markedScalar_eq_iff_norm_sq u _ _).mp hneg
  have hquad := frobeniusSq_opposite_perturbations H D t
  rw [hp, hn] at hquad
  have hstrict : 0 < (2 * t ^ 2) * frobeniusSq D := by
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero ht)) (frobeniusSq_pos_of_ne_zero hD)
  linarith

variable {E : Type*} [Fintype E] [DecidableEq E]

private theorem markedBatchScalar_update_sub (u : E → ℝ) (H : E → Matrix I J ℝ)
    (e : E) (G : Matrix I J ℝ) :
    markedBatchScalar u (Function.update H e G) - markedBatchScalar u H =
      markedScalar (u e) G - markedScalar (u e) (H e) := by
  classical
  unfold markedBatchScalar
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
  · simp
  · intro x _ hxe
    simp [Function.update_of_ne hxe]

/-- Perturbing only one example in a nonzero matrix direction changes the
batch entry for at least one of the two signs of every nonzero step. -/
theorem markedBatchScalar_opposite_perturbations (u : E → ℝ) (H : E → Matrix I J ℝ)
    (e : E) (D : Matrix I J ℝ) {t : ℝ} (ht : t ≠ 0) (hD : D ≠ 0) :
    markedBatchScalar u (Function.update H e (H e + t • D)) ≠ markedBatchScalar u H ∨
      markedBatchScalar u (Function.update H e (H e - t • D)) ≠ markedBatchScalar u H := by
  have htransfer (G : Matrix I J ℝ) (h : markedScalar (u e) G ≠ markedScalar (u e) (H e)) :
      markedBatchScalar u (Function.update H e G) ≠ markedBatchScalar u H := by
    intro heq
    have hsub := markedBatchScalar_update_sub u H e G
    rw [heq, sub_self] at hsub
    exact h (sub_eq_zero.mp hsub.symm)
  exact (markedScalar_opposite_perturbations (u e) (H e) D ht hD).imp (htransfer _) (htransfer _)

end MatrixComplexity.PerExampleGradientClipping
