import MatrixComplexityLean.PolynomialAttentionReduction
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Domain and local denominator recovery for exact polynomial attention

The even Taylor truncation of the exponential is strictly positive on the
whole real line. The attention denominator is therefore positive for every
nonempty key set, and differentiating locally in any value coordinate
recovers both the denominator and the unnormalized readout.
-/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention

open Filter Set
open scoped BigOperators Topology

/-- The degree-`r` Taylor truncation of the exponential at zero. -/
def expTaylor (r : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (r + 1), x ^ k / (k.factorial : ℝ)

private theorem iteratedDeriv_realExp (k : ℕ) :
    iteratedDeriv k Real.exp = Real.exp := by
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]

/-- Lemma 3.1, including the negative-score case via the sign of the remainder. -/
theorem expTaylor_pos {r : ℕ} (hr : Even r) (x : ℝ) : 0 < expTaylor r x := by
  by_cases hx : 0 ≤ x
  · have hone : 1 ≤ expTaylor r x := by
      simpa [expTaylor] using
        (Finset.single_le_sum
          (f := fun k : ℕ => x ^ k / (k.factorial : ℝ))
          (fun k _ => div_nonneg (pow_nonneg hx k) (Nat.cast_nonneg k.factorial))
          (Finset.mem_range.mpr (Nat.zero_lt_succ r)))
    exact zero_lt_one.trans_le hone
  · have hxneg : x < 0 := lt_of_not_ge hx
    have hne : (0 : ℝ) ≠ x := ne_of_gt hxneg
    have htaylor : taylorWithinEval Real.exp r (uIcc 0 x) 0 x = expTaylor r x := by
      rw [taylor_within_apply, expTaylor]
      apply Finset.sum_congr rfl
      intro k _
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
          Real.contDiff_exp.contDiffAt left_mem_uIcc, iteratedDeriv_realExp]
      simp [div_eq_mul_inv, mul_comm, smul_eq_mul]
    obtain ⟨z, _, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := r) hne
      Real.contDiff_exp.contDiffOn
    rw [htaylor, iteratedDeriv_realExp, sub_zero] at hrem
    have hodd : Odd (r + 1) := hr.add_one
    have hneg : Real.exp x - expTaylor r x < 0 := by
      rw [hrem]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos z) (hodd.pow_neg hxneg))
        (Nat.cast_pos.mpr (Nat.factorial_pos _))
    exact (Real.exp_pos x).trans (sub_neg.mp hneg)

/-- The denominator of a row with a nonempty collection of keys is positive. -/
theorem expTaylor_denominator_pos {J : Type*} [Fintype J] [Nonempty J]
    {r : ℕ} (hr : Even r) (scores : J → ℝ) : 0 < ∑ j, expTaylor r (scores j) := by
  classical
  obtain ⟨j⟩ := ‹Nonempty J›
  exact (expTaylor_pos hr (scores j)).trans_le
    (Finset.single_le_sum (fun k _ => (expTaylor_pos hr (scores k)).le) (Finset.mem_univ j))

/-- Correct evaluation on a neighborhood of a value-axis slice suffices for
recovering the denominator and numerator at its base point. -/
theorem recover_expTaylor_row_locally {J : Type*} [Fintype J] [DecidableEq J]
    {r : ℕ} (hr : Even r) (scores values : J → ℝ) (anchor : J) (row : ℝ → ℝ)
    (hrow : row =ᶠ[𝓝 (0 : ℝ)] fun t =>
      (∑ j, expTaylor r (scores j) * (values j + if j = anchor then t else 0)) /
        (∑ j, expTaylor r (scores j))) :
    let recoveredDen := expTaylor r (scores anchor) / deriv row 0
    recoveredDen = (∑ j, expTaylor r (scores j)) ∧
      row 0 * recoveredDen = ∑ j, expTaylor r (scores j) * values j := by
  letI : Nonempty J := ⟨anchor⟩
  have hvalue := hrow.eq_of_nhds
  have hderiv := hrow.deriv_eq
  change expTaylor r (scores anchor) / deriv row 0 = (∑ j, expTaylor r (scores j)) ∧
    row 0 * (expTaylor r (scores anchor) / deriv row 0) = _
  rw [hvalue, hderiv]
  exact recover_normalized_numerator (fun j => expTaylor r (scores j)) values anchor
    (expTaylor_denominator_pos hr scores).ne' (expTaylor_pos hr (scores anchor)).ne'

end MatrixComplexity.ExactPolynomialAttention
