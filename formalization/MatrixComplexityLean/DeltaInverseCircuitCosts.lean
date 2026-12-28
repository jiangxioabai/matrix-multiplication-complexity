import MatrixComplexityLean.DeltaPaddedTriangularCircuit
import MatrixComplexityLean.DeltaUpperCosts

/-!
# Work and depth of the constructed triangular inverse

The work recurrence uses the real geometric ratio `2^τ` of the square
multiplication family. The padding step changes its work by a constant
factor and its depth by at most the rounding of the binary logarithm.
-/

namespace MatrixComplexity.DeltaRule

private theorem inverse_work_geometric (work : ℕ → ℝ) {q overhead : ℝ}
    (hq : 3 ≤ q) (h0 : work 0 = 0) (hoverhead : 0 ≤ overhead)
    (hstep : ∀ k, work (k + 1) ≤ 2 * work k + overhead * q ^ k) (k : ℕ) :
    work k ≤ overhead * q ^ k := by
  have hq' : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 3).trans hq
  induction k with
  | zero => simpa only [h0, pow_zero, mul_one] using hoverhead
  | succ k ih =>
    calc
      _ ≤ 2 * work k + overhead * q ^ k := hstep k
      _ ≤ 2 * (overhead * q ^ k) + overhead * q ^ k := by linarith
      _ = (3 * overhead) * q ^ k := by ring
      _ ≤ (q * overhead) * q ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hoverhead) (pow_nonneg hq' _)
      _ = _ := by rw [pow_succ]; ring

theorem powerTwoInverse_workBound_le (multiply : PowerTwoMultiplicationProvider) {A τ : ℝ}
    (hA : 0 ≤ A) (hτ : 2 ≤ τ)
    (hmul : ∀ k, ((multiply k).toMatrixProgram.workBound : ℝ) ≤ A * ((2 : ℝ) ^ k) ^ τ)
    (k : ℕ) : ((powerTwoInverseProgram multiply k).toMatrixProgram.workBound : ℝ) ≤
      (2 * A + 1) * ((2 : ℝ) ^ k) ^ τ := by
  let q : ℝ := (2 : ℝ) ^ τ
  have hq₄ : 4 ≤ q := by
    have h : (2 : ℝ) ^ (2 : ℝ) ≤ q := Real.rpow_le_rpow_of_exponent_le (by norm_num) hτ
    norm_num [Real.rpow_two] at h
    exact h
  have hpower (j : ℕ) : ((2 : ℝ) ^ j) ^ τ = q ^ j :=
    (Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) τ j).symm
  rw [hpower]
  refine inverse_work_geometric (fun j => ((powerTwoInverseProgram multiply j).workBound : ℝ)) (overhead := 2*A+1) ((by norm_num : (3 : ℝ) ≤ 4).trans hq₄)
    (by simp) (by linarith) ?_ k
  intro j
  rw [powerTwoInverseProgram_work_succ]
  push_cast
  have hsquare : (2 : ℝ) ^ j * (2 : ℝ) ^ j ≤ q ^ j := by
    rw [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num]
    exact pow_le_pow_left₀ (by norm_num) hq₄ _
  have hM := hmul j
  rw [hpower] at hM
  linarith

private theorem two_pow_clog_le_twice (n : ℕ) (hn : 0 < n) : (2 : ℕ) ^ Nat.clog 2 n ≤ 2 * n := by
  rcases eq_or_lt_of_le (show 1 ≤ n from hn) with hn' | hn'
  · subst n
    simp
  · have hk : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) hn'
    calc
      2 ^ Nat.clog 2 n = 2 ^ (Nat.clog 2 n - 1 + 1) := by rw [Nat.sub_add_cancel hk]
      _ = 2 * 2 ^ (Nat.clog 2 n - 1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ 2 * n := Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self (by norm_num) hn').le

theorem paddedInverse_workBound_le (multiply : PowerTwoMultiplicationProvider) {A τ : ℝ}
    (hA : 0 ≤ A) (hτ : 2 ≤ τ)
    (hmul : ∀ k, ((multiply k).toMatrixProgram.workBound : ℝ) ≤ A * ((2 : ℝ) ^ k) ^ τ)
    (n : ℕ) (hn : 0 < n) : ((paddedUnitLowerInverseCircuit multiply n).toMatrixProgram.workBound : ℝ) ≤
      ((2 * A + 1) * (2 : ℝ) ^ τ) * (n : ℝ) ^ τ := by
  rw [paddedUnitLowerInverseCircuit_workBound]
  have hpad : (2 : ℝ) ^ Nat.clog 2 n ≤ 2 * (n : ℝ) := by
    exact_mod_cast two_pow_clog_le_twice n hn
  refine (powerTwoInverse_workBound_le multiply hA hτ hmul _).trans ?_
  calc
    _ ≤ (2 * A + 1) * (2 * (n : ℝ)) ^ τ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hpad ((by norm_num : (0 : ℝ) ≤ 2).trans hτ)) (by linarith)
    _ = _ := by rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]; ring

theorem paddedInverse_depthBound_le (multiply : PowerTwoMultiplicationProvider) (D : ℕ)
    (hmul : ∀ k, (multiply k).toMatrixProgram.depthBound ≤ D * (k + 1)) (n : ℕ) :
    (paddedUnitLowerInverseCircuit multiply n).toMatrixProgram.depthBound ≤
      (2 * D + 1) * (Nat.clog 2 n * Nat.clog 2 n) := by
  rw [paddedUnitLowerInverseCircuit_depthBound]
  let depth := fun k => (powerTwoInverseProgram multiply k).toMatrixProgram.depthBound
  have hstep (k : ℕ) : depth (k + 1) ≤ depth k + (2 * D + 1) * (k + 1) := by
    change (powerTwoInverseProgram multiply (k + 1)).toMatrixProgram.depthBound ≤ _
    rw [powerTwoInverseProgram_depth_succ]
    nlinarith [hmul k]
  simpa only [depth, powerTwoInverseProgram_depth_zero, zero_add] using
    blockInverse_depth_le depth (2 * D + 1) hstep (Nat.clog 2 n)

end MatrixComplexity.DeltaRule
