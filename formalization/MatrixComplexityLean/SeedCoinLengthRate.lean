import MatrixComplexityLean.SeedCoinConverse
import MatrixComplexityLean.SeedCoinFirst

/-! # Internal tolerance, test length and the leading coefficient of the bit budget -/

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

theorem log_growth : PowerGrowth (fun n : ℕ => log (n:ℝ)) 0 := by
  refine ⟨?_,?_⟩
  · intro δ hδ
    exact ⟨1,zero_lt_one,by simpa using eventually_log_pow_bound hδ zero_lt_one 1⟩
  intro δ hδ
  filter_upwards [eventually_log_ge 1,eventually_ge_atTop (1:ℕ)] with n hn hn'
  exact (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn') (by linarith)).trans hn

theorem log_power_rate (hk : 0 < K) :
    PowerGrowth (fun n : ℕ => log ((n:ℝ)^K)) 0 := by
  have h := log_growth.scale hk
  apply h.mono h
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Real.log_rpow (by positivity)]
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.log_rpow (by positivity)]

def factor (K : ℝ) (e : ℕ → ℝ) (n : ℕ) := 4*stretch ((n:ℝ)^K) (e n)
def count (K : ℝ) (e : ℕ → ℝ) (n : ℕ) := fresh ((n:ℝ)^K) (e n)
def err (K : ℝ) (e : ℕ → ℝ) (n : ℕ) := tolerance ((n:ℝ)^K) (e n)

theorem Schedule.factor_rate (h : Schedule w e β) (hk : 0 < K) :
    PowerGrowth (factor K e) β := by
  have ha := (PowerGrowth.const (c:=1) zero_lt_one).div h.decay
  have hb := ((log_power_rate hk).max ha).scale (show (0:ℝ)<4 by norm_num)
  rw [zero_sub,neg_neg,max_eq_right h.exponent] at hb
  exact hb

theorem Schedule.den (h : Schedule w e β) (hk : 0 < K) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ factor K e n ∧ 1 ≤ (n:ℝ)^K ∧ 0 < err K e n ∧ err K e n ≤ e n := by
  filter_upwards [h.valid,eventually_ge_atTop (1:ℕ)] with n he hn
  have ht := tolerance_pos ((n:ℝ)^K) he.1
  refine ⟨?_,Real.one_le_rpow (by exact_mod_cast hn) hk.le,ht,?_⟩
  · unfold factor
    linarith [stretch_one ((n:ℝ)^K) he.1 (he.2.1.le.trans he.2.2)]
  unfold err
  linarith [tolerance_le ((n:ℝ)^K) he.1]

theorem Schedule.tape_rate (h : Schedule w e β) (hk : 0 < K) :
    Grows (fun n => 2^count K e n) (K+β) := by
  have ha := (h.factor_rate hk).mul (size_rate K)
  rw [add_comm] at ha
  apply ha.mono (ha.scale (show (0:ℝ)<2 by norm_num))
  · filter_upwards [h.den hk] with n he
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact width_spec (mul_pos (by linarith [he.1]) (by linarith [he.2.1]))
  filter_upwards [h.den hk] with n he
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact width_cap (one_le_mul_of_one_le_of_one_le he.1 he.2.1)

theorem Schedule.length_bound (h : Schedule w e β) (hk : 0 < K) (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, (count K e n:ℝ)+C ≤ (K+β+δ)*lg n := by
  filter_upwards [lg_upper (h.tape_rate hk) hδ C] with n hn
  rw [Nat.cast_pow,Nat.cast_ofNat,lg,log_pow,mul_div_cancel_right₀ _ logTwo.ne'] at hn
  exact hn

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
