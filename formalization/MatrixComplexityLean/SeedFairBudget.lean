import MatrixComplexityLean.SeedSquare
import MatrixComplexityLean.SeedCoinEntropy

/-! # Converting fair bits and a possibly decaying error into a certification exponent -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Rates
open Deck Construction Real DeltaRule.RectangularRankPowerProgram
variable {F : Type} [RCLike F] {R : Rules F} {e : ℕ → Setup}
    {P D Q H X Y Z K G B : ℝ}
    {u : Use} {b : Risk}


variable {j : ℕ → ℕ}

theorem bit_growth (h : Tendsto (fun n => (j n:ℝ)/Coin.lg n) atTop (𝓝 K)) :
    Grows (fun n => 2^j n) K := by
  apply PowerGrowth.iff_error.mpr
  refine ⟨fun n => (j n:ℝ)/Coin.lg n-K,by simpa using h.sub_const K,?_⟩
  filter_upwards [eventually_cast_one_lt] with n hn
  rw [show K+((j n:ℝ)/Coin.lg n-K)=(j n:ℝ)/Coin.lg n by ring,Nat.cast_pow,Nat.cast_ofNat]
  apply Real.log_injOn_pos (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity))
  rw [Real.log_pow,Real.log_rpow (by positivity),Coin.lg]
  field_simp [(Real.log_pos hn).ne',Coin.logTwo.ne']

theorem required_growth (hk : Grows (fun n => (e n).s) K)
    (he : PowerGrowth (fun n => (e n).ε) (-β)) :
    Grows (fun n => (e n).need) (max 0 (K-β)) := by
  have hh := (PowerGrowth.const zero_lt_one).max (hk.mul he)
  rw [← sub_eq_add_neg] at hh
  apply hh.mono (hh.scale (show (0:ℝ)<2 by norm_num))
  · filter_upwards with n
    rw [Setup.need,threshold,Nat.cast_add,Nat.cast_one]
    exact max_le (by simp) (by linarith [Nat.lt_floor_add_one ((e n).ε*(e n).s)])
  filter_upwards with n
  rw [Setup.need,threshold,Nat.cast_add,Nat.cast_one]
  have hp := (e n).he
  linarith [le_max_left (1:ℝ) ((e n).s*(e n).ε),le_max_right (1:ℝ) ((e n).s*(e n).ε),
    Nat.floor_le (mul_nonneg hp (Nat.cast_nonneg (α:=ℝ) (e n).s))]

theorem bit_shape (hs : ∀ᶠ n in atTop, (e n).p=n ∧ (e n).d=n ∧ (e n).q=n ∧ (e n).s=2^j n)
    (h : Tendsto (fun n => (j n:ℝ)/Coin.lg n) atTop (𝓝 K))
    (he : PowerGrowth (fun n => (e n).ε) (-β))
    (hg : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ (e n).c-(e n).ε) :
    Shape e 1 1 1 (max 0 (K-β)) := by
  have hx := bit_growth h
  have hk : Grows (fun n => (e n).s) K := by
    apply hx.mono hx <;> filter_upwards [hs] with n hn <;> simp only [hn.2.2.2,le_refl]
  refine ⟨?_,?_,?_,required_growth hk he,⟨K,hk.upper⟩,hg⟩
  · apply PowerGrowth.nat.mono PowerGrowth.nat <;> filter_upwards [hs] with n hn <;> simp [hn.1]
  · apply PowerGrowth.nat.mono PowerGrowth.nat <;> filter_upwards [hs] with n hn <;> simp [hn.2.1]
  apply PowerGrowth.nat.mono PowerGrowth.nat <;> filter_upwards [hs] with n hn <;> simp [hn.2.2.1]

end Rates

end Machines

end MatrixComplexity.LimitedRandomness
