import MatrixComplexityLean.DeltaBlockBatching
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs

/-!
# From powered Delta batches to every rectangular size

A general size lies between consecutive powers of the outer dimension.
Restricting the larger powered product to that size gives the arithmetic
exponent parameter suggested by the geometric term budget.
-/

namespace MatrixComplexity.DeltaRule

private theorem exists_between_consecutive_powers {s N : ℕ} (hs : 1 < s)
    (hN : 1 < N) : ∃ k : ℕ, s ^ k < N ∧ N ≤ s ^ (k + 1) := by
  have he : ∃ k : ℕ, N ≤ s ^ (k + 1) := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt N hs
    exact ⟨k, hk.le.trans (pow_le_pow_right' hs.le (Nat.le_succ k))⟩
  refine ⟨Nat.find he, ?_, Nat.find_spec he⟩
  generalize hk : Nat.find he = k
  cases k with
  | zero => simpa using hN
  | succ k =>
    have hmin : k < Nat.find he := by simpa only [hk] using Nat.lt_succ_self k
    exact lt_of_not_ge (Nat.find_min he hmin)

/-- An `r`-term decomposition of `h` products of shape `(s,p,s)`, with at
most `q` groups of `h` terms, gives an exact rank budget at every size `N`
for rectangular multiplication with inner width `ceil(N^α)`. -/
theorem exists_rectangularDecomposition_of_batchedCoefficientPowers
    {h s p r q : ℕ} (hh : 0 < h) (hs : 1 < s) (hq : 0 < q)
    (hcapacity : r ≤ q * h) (D : BatchedCoefficientDecomposition h s p s r)
    {α : ℝ} (hα : 0 ≤ α) (hp : (s : ℝ) ^ α ≤ (p : ℝ))
    {N : ℕ} (hN : 1 < N) :
    ∃ R : ℕ, Nonempty (CoefficientDecomposition
      (rectangularCoefficients (I := Fin N) (J := Fin ⌈(N : ℝ) ^ α⌉₊) (K := Fin N)) (Fin R)) ∧
      (R : ℝ) ≤ (r : ℝ) * (N : ℝ) ^ (Real.log q / Real.log s) := by
  obtain ⟨k, hklt, hkle⟩ := exists_between_consecutive_powers hs hN
  have hsreal : (1 : ℝ) < s := by exact_mod_cast hs
  have hqreal : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hspos : (0 : ℝ) < s := zero_lt_one.trans hsreal
  have hqpos : (0 : ℝ) < q := zero_lt_one.trans_le hqreal
  have hlog : 0 < Real.log (s : ℝ) := Real.log_pos hsreal
  have hinner : ⌈(N : ℝ) ^ α⌉₊ ≤ p ^ (k + 1) := by
    apply Nat.ceil_le.mpr
    have hkle' : (N : ℝ) ≤ (s : ℝ) ^ (k + 1) := by exact_mod_cast hkle
    calc
      (N : ℝ) ^ α ≤ ((s : ℝ) ^ (k + 1)) ^ α := Real.rpow_le_rpow (Nat.cast_nonneg N) hkle' hα
      _ = ((s : ℝ) ^ α) ^ (k + 1) := (Real.rpow_pow_comm hspos.le _ _).symm
      _ ≤ (p : ℝ) ^ (k + 1) := pow_le_pow_left₀ (Real.rpow_nonneg hspos.le _) hp _
      _ = (↑(p ^ (k + 1)) : ℝ) := by rw [Nat.cast_pow]
  refine ⟨r * q ^ k, ⟨restrictRectangularShape hkle hinner hkle
    (singleCoefficientPowers ⟨0, hh⟩ hcapacity D k)⟩, ?_⟩
  let ρ := Real.log (q : ℝ) / Real.log (s : ℝ)
  have hρ : 0 ≤ ρ := div_nonneg (Real.log_nonneg hqreal) hlog.le
  have he : (s : ℝ) ^ ρ = (q : ℝ) := by
    dsimp [ρ]
    rw [Real.rpow_def_of_pos hspos, mul_comm, div_mul_cancel₀ _ hlog.ne', Real.exp_log hqpos]
  have hklt' : (s : ℝ) ^ k ≤ (N : ℝ) := by exact_mod_cast hklt.le
  change (↑(r * q ^ k) : ℝ) ≤ (r : ℝ) * (N : ℝ) ^ ρ
  calc
    (↑(r * q ^ k) : ℝ) = (r : ℝ) * (q : ℝ) ^ k := by rw [Nat.cast_mul, Nat.cast_pow]
    _ = (r : ℝ) * ((s : ℝ) ^ k) ^ ρ := by rw [← he, Real.rpow_pow_comm hspos.le]
    _ ≤ (r : ℝ) * (N : ℝ) ^ ρ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (pow_nonneg hspos.le _) hklt' hρ) (Nat.cast_nonneg r)

end MatrixComplexity.DeltaRule
