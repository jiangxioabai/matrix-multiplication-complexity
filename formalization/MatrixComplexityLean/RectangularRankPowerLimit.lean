import MatrixComplexityLean.DeltaExactRankExponent
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log

/-!
# From rank bounds for tensor powers to a rectangular exponent

A polynomial overhead in the power level has zero effect on the matrix
multiplication exponent. This form is suited to exact rank bounds built
from near-rank decompositions and coefficient interpolation.
-/

namespace MatrixComplexity.DeltaRule

open Filter

/-- Exact ranks bounded by a fixed polynomial times `r^(k+1)` at the
powered shapes supply the corresponding rectangular rank exponent. -/
theorem rectangularRankAdmissible_of_polynomial_powerBounds
    {s p r D : ℕ} (hs : 1 < s) (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a)
    (hp : (s : ℝ) ^ a ≤ (p : ℝ))
    (hpower : ∀ k : ℕ, Nonempty (CoefficientDecomposition
      (rectangularCoefficients (I := Fin (s ^ (k + 1))) (J := Fin (p ^ (k + 1)))
        (K := Fin (s ^ (k + 1)))) (Fin ((k + 2) ^ D * r ^ (k + 1))))) :
    RectangularRankAdmissible a (Real.log r / Real.log s) := by
  let ρ := Real.log (r : ℝ) / Real.log (s : ℝ)
  have hs' : (1 : ℝ) < s := by exact_mod_cast hs
  have hspos : (0 : ℝ) < s := zero_lt_one.trans hs'
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hr)
  have hlog : 0 < Real.log (s : ℝ) := Real.log_pos hs'
  have hρ : 0 ≤ ρ := div_nonneg (Real.log_nonneg hr') hlog.le
  have hbase : (s : ℝ) ^ ρ = r := by
    dsimp [ρ]
    rw [Real.rpow_def_of_pos hspos, mul_comm, div_mul_cancel₀ _ hlog.ne',
      Real.exp_log (zero_lt_one.trans_le hr')]
  intro ε hε
  let q := (s : ℝ) ^ ε
  have hq : 1 < q := Real.one_lt_rpow hs' hε
  have hqpos : 0 < q := zero_lt_one.trans hq
  have hpoly : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ D ≤ q ^ k := by
    have hlittle := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) D hq
    filter_upwards [hlittle.bound (show (0 : ℝ) < 1 from zero_lt_one)] with k hk
    have hkpow : 0 ≤ (k : ℝ) ^ D := pow_nonneg (Nat.cast_nonneg k) D
    have hqpow : 0 ≤ q ^ k := pow_nonneg hqpos.le k
    simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg hkpow, abs_of_nonneg hqpow] using hk
  have hlogt : Tendsto (fun N => Nat.log s N + 2) atTop atTop := by
    refine tendsto_atTop.mpr (fun K => (eventually_ge_atTop (s ^ K)).mono (fun N hN => ?_))
    exact (Nat.le_log_of_pow_le hs hN).trans (Nat.le_add_right _ _)
  refine ⟨(r : ℝ) * q ^ 2, mul_pos (zero_lt_one.trans_le hr') (pow_pos hqpos _), ?_⟩
  filter_upwards [hlogt.eventually hpoly, eventually_ge_atTop (1 : ℕ)] with N hpolyN hN
  let k := Nat.log s N
  have hkle : s ^ k ≤ N := Nat.pow_log_le_self s (Nat.ne_of_gt hN)
  have hhi : N ≤ s ^ (k + 1) := (Nat.lt_pow_succ_log_self hs N).le
  have hinner : ⌈(N : ℝ) ^ a⌉₊ ≤ p ^ (k + 1) := by
    apply Nat.ceil_le.mpr
    have hhi' : (N : ℝ) ≤ (s : ℝ) ^ (k + 1) := by exact_mod_cast hhi
    calc
      (N : ℝ) ^ a ≤ ((s : ℝ) ^ (k + 1)) ^ a := Real.rpow_le_rpow (Nat.cast_nonneg _) hhi' ha
      _ = ((s : ℝ) ^ a) ^ (k + 1) := (Real.rpow_pow_comm hspos.le _ _).symm
      _ ≤ (p : ℝ) ^ (k + 1) := pow_le_pow_left₀ (Real.rpow_nonneg hspos.le _) hp _
      _ = _ := by rw [Nat.cast_pow]
  obtain ⟨B⟩ := hpower k
  refine ⟨(k + 2) ^ D * r ^ (k + 1), ⟨restrictRectangularShape hhi hinner hhi B⟩, ?_⟩
  have hkle' : (s : ℝ) ^ k ≤ (N : ℝ) := by exact_mod_cast hkle
  have hpoly' : ((k : ℝ) + 2) ^ D ≤ q ^ (k + 2) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hpolyN
  calc
    (↑((k + 2) ^ D * r ^ (k + 1)) : ℝ) = ((k : ℝ) + 2) ^ D * (r : ℝ) ^ (k + 1) := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    _ ≤ q ^ (k + 2) * (r : ℝ) ^ (k + 1) :=
      mul_le_mul_of_nonneg_right hpoly' (pow_nonneg (zero_le_one.trans hr') _)
    _ = ((r : ℝ) * q ^ 2) * ((r : ℝ) ^ k * q ^ k) := by
      rw [pow_add q k 2, pow_succ (r : ℝ) k]
      ring
    _ = ((r : ℝ) * q ^ 2) * (((s : ℝ) ^ k) ^ (ρ + ε)) := by
      congr 1
      rw [← hbase, show q = (s : ℝ) ^ ε from rfl, Real.rpow_pow_comm hspos.le,
        Real.rpow_pow_comm hspos.le]
      exact (Real.rpow_add (pow_pos hspos _) _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (pow_nonneg hspos.le _) hkle' (add_nonneg hρ hε.le))
      (mul_nonneg (zero_le_one.trans hr') (pow_nonneg hqpos.le _))

/-- The stronger exact ranks for all powers imply a finite lower bound for
the rank parameter (r) of the base tensor. -/
theorem rectangularRankExponent_powerLowerBound
    {s p r D : ℕ} (hs : 1 < s) (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a)
    (hp : (s : ℝ) ^ a ≤ (p : ℝ))
    (hpower : ∀ k : ℕ, Nonempty (CoefficientDecomposition
      (rectangularCoefficients (I := Fin (s ^ (k + 1))) (J := Fin (p ^ (k + 1)))
        (K := Fin (s ^ (k + 1)))) (Fin ((k + 2) ^ D * r ^ (k + 1))))) :
    (s : ℝ) ^ rectangularRankExponent a ≤ r := by
  have hadm := rectangularRankAdmissible_of_polynomial_powerBounds hs hr ha hp hpower
  have hρ : rectangularRankExponent a ≤ Real.log (r : ℝ) / Real.log (s : ℝ) := by
    apply csInf_le (show BddBelow {τ | RectangularRankAdmissible a τ} from
      ⟨0, fun τ hτ => rectangularRankAdmissible_nonneg hτ⟩)
    exact hadm
  have hs' : (1 : ℝ) < s := by exact_mod_cast hs
  calc
    _ ≤ (s : ℝ) ^ (Real.log (r : ℝ) / Real.log (s : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hs'.le hρ
    _ = r := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans hs'), mul_comm,
        div_mul_cancel₀ _ (Real.log_pos hs').ne', Real.exp_log (Nat.cast_pos.mpr hr)]

end MatrixComplexity.DeltaRule
