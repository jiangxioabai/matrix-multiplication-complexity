import MatrixComplexityLean.AsymptoticGrowth
import Mathlib.Algebra.Order.Floor.Defs

/-!
# Verification cost from the finite rank and circuit bounds

The coefficient-rank lower bound gives the number of nonlinear gates.
The one-comparison construction adds a quadratic arithmetic cost. These
finite bounds yield the exponent conclusion once supplied for each size.
-/

namespace MatrixComplexity.MatrixProductVerification

open Filter
open scoped Topology

/-- The integer gate bound of Theorem 4.1 follows from the finite border-rank
lower bound and the factor-six reduction. -/
theorem ceil_nonlinear_lowerBound_of_rank_bounds {N gates : ℕ} {γ rank : ℝ}
    (hRank : (N : ℝ) ^ γ ≤ rank) (hGates : rank ≤ 6 * (gates : ℝ)) :
    ⌈(N : ℝ) ^ γ / 6⌉₊ ≤ gates := by
  apply Nat.ceil_le.mpr
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr (by
    simpa only [mul_comm] using hRank.trans hGates)

/-- A quadratic verification overhead and the finite factor-six lower bound
give the same growth exponent as rectangular multiplication, including the
one comparison in the total verification cost. -/
theorem verification_growth_of_finite_bounds
    {multiplicationCost verificationCost : ℕ → ℝ} {γ : ℝ} (hγ : 2 ≤ γ)
    (hMultiply : AsymptoticCosts.Admissible multiplicationCost γ)
    (hLower : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ γ ≤ 6 * verificationCost N)
    (hUpper : ∀ᶠ N : ℕ in atTop,
      verificationCost N ≤ multiplicationCost N + 3 * (N : ℝ) ^ (2 : ℝ) + 1) :
    ∃ error : ℕ → ℝ, Tendsto error atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, verificationCost N = (N : ℝ) ^ (γ + error N) := by
  have hlower := AsymptoticCosts.lowerBound_of_scaled_bound
    (by norm_num : (0 : ℝ) < 6) hLower
  have hreduce : ∀ᶠ N : ℕ in atTop,
      verificationCost N ≤ 1 * multiplicationCost N + 4 * (N : ℝ) ^ (2 : ℝ) := by
    filter_upwards [hUpper, eventually_ge_atTop (1 : ℕ)] with N hv hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hpower : 1 ≤ (N : ℝ) ^ (2 : ℝ) := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow (zero_le_one : (0 : ℝ) ≤ 1) hN' (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hupper : AsymptoticCosts.Admissible verificationCost γ := by
    simpa only [max_eq_left hγ] using
      AsymptoticCosts.admissible_of_overhead (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num : (0 : ℝ) ≤ 4) hMultiply hreduce
  exact AsymptoticCosts.exists_tendsto_zero_rpow_of_upper_lower hupper hlower

end MatrixComplexity.MatrixProductVerification
