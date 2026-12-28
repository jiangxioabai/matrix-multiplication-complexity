import MatrixComplexityLean.SeedCoinReading
import MatrixComplexityLean.SeedCoinInverse

/-! # Leading coefficients of binary logarithms -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Coin
open Deck Construction Rates Real
open DeltaRule.RectangularRankPowerProgram
variable {a b c t u x y z η B D E G H J K M S T U V W X Y Z : ℝ}
    {s t₀ : Finset A} {f : A → ℕ}
variable {e w g : ℕ → ℝ} {j₀ : ℕ → ℕ}

theorem size_rate (x : ℝ) : PowerGrowth (fun n : ℕ => (n:ℝ)^x) x := by
  simpa using PowerGrowth.nat.rpow x

theorem lg_mono (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  div_le_div_of_nonneg_right (log_le_log hx h) logTwo.le

theorem lg_exp (hx : 0 < x) (t : ℝ) : lg (x^t) = t*lg x := by
  rw [lg,lg,log_rpow hx,mul_div_assoc]

theorem lg_large : Tendsto (fun n : ℕ => lg n) atTop atTop :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const logTwo

theorem lg_lower (hf : PowerGrowth g X) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (X-δ)*lg n ≤ lg (g n) := by
  filter_upwards [hf.lower _ hδ,eventually_gt_atTop (0:ℕ)] with n hn hp
  rw [← lg_exp (by positivity)]
  exact lg_mono (by positivity) hn

theorem lg_upper (hf : PowerGrowth g X) (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, lg (g n)+C ≤ (X+δ)*lg n := by
  filter_upwards [eventually_le_rpow_of_admissible hf.upper (half_pos hδ),hf.pos,
    eventually_gt_atTop (0:ℕ),lg_large.eventually (eventually_ge_atTop (C/(δ/2)))]
    with n hn hp hd he
  have h := lg_mono hp hn
  rw [lg_exp (by positivity)] at h
  linarith [(div_le_iff₀ (half_pos hδ)).mp he]

theorem dominates (hf : Admissible g X) (hx : X < Y) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 144*g n ≤ δ*(n:ℝ)^Y := by
  have h := eventually_le_rpow_of_admissible
    (hf.scale (show 0 < 144/δ by positivity)) (sub_pos.mpr hx)
  filter_upwards [h] with n hn
  rw [add_sub_cancel,div_mul_eq_mul_div] at hn
  rw [mul_comm δ]
  exact (div_le_iff₀ hδ).mp hn

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
