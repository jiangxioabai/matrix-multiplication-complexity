import MatrixComplexityLean.NaturalWorkGrowth
import MatrixComplexityLean.WeightedProductWork

/-!
# Two estimates shared by the exact, preprocessed and approximate attention bounds

Removing a reference column costs only a constant factor in the lower
power estimate. A rectangular product and a quadratic readout have the
matching upper exponent.
-/

noncomputable section
namespace MatrixComplexity

open AsymptoticCosts CircuitWork DeltaRule Filter

namespace PreprocessedAttention

variable {a β : ℝ}

theorem batch_lower_growth (ha : 0 ≤ a) (hb : 0 ≤ β) :
    LowerBound (fun N => (rectRank (side β N) (side a N) (N-1):ℝ)/2) (rankOmega β a 1) := by
  let γ := rankOmega β a 1
  apply lowerBound_of_scaled_bound (C:=2^γ * 2) (by positivity)
  filter_upwards [eventually_ge_atTop (3:ℕ)] with N hn
  have h1 : (N:ℝ) ≤ 2*((N-1:ℕ):ℝ) := by exact_mod_cast (by omega : N ≤ 2*(N-1))
  have h2 := weighted_exact_lower hb ha zero_le_one (d:=N-1) (by omega)
  unfold weightedRank at h2
  rw [side_unit] at h2
  have hm (c : ℝ) (hc : 0 ≤ c) : side c (N-1) ≤ side c N :=
    Nat.ceil_mono (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.sub_le N 1) hc)
  have hr := rectRank_mono (hm β hb) (hm a ha) (le_refl (N-1))
  refine (Real.rpow_le_rpow (Nat.cast_nonneg N) h1 (omega_nonneg hb ha zero_le_one)).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
  exact (mul_le_mul_of_nonneg_left (h2.trans (Nat.cast_le.mpr hr))
    (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) γ)).trans_eq (by ring)

end PreprocessedAttention

namespace AttentionPrecision

variable {α : ℝ} {W : ℕ → ℕ}

theorem high_upper (ha : 0 ≤ α)
    (hw : ∀ᶠ n in atTop, W n ≤ rectWork n (side α n) n + 4*n*n+n) :
    NatUpper W (rankOmega 1 α 1) := by
  have h2 : 2 ≤ rankOmega 1 α 1 := by
    simpa [one_add_one_eq_two] using (omega_pairs zero_le_one ha zero_le_one).2.2
  have hr : NatUpper (fun n => rectWork n (side α n) n) (rankOmega 1 α 1) := by
    have h := (weighted_work_growth zero_le_one ha zero_le_one).upper
    rwa [show weightedWork 1 α 1 = fun n => (rectWork n (side α n) n:ℝ) by funext n; simp [weightedWork]] at h
  have hn : NatUpper (fun n => n) 1 := PowerGrowth.nat.upper
  have ha' := ((NatUpper.scale 4 hn).mul hn).weaken
    (show 1+1 ≤ rankOmega 1 α 1 by linarith)
  exact ((hr.add ha').add (hn.weaken (by linarith))).reduce hw

end AttentionPrecision

end MatrixComplexity
