import MatrixComplexityLean.SeedPriceScale
import MatrixComplexityLean.SeedCoinDirect
import MatrixComplexityLean.SeedCoinLengthRate

/-! # Holding the error small while rounding the list to a power of two -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Accounting
open Deck Geometry
open Construction DeltaRule.RectangularRankPowerProgram Real
variable {R Z t c η : ℝ}
open Coin

def twice (n : ℕ) := 2*(n:ℝ)^2

theorem twice_large (hn : 2 ≤ (n:ℝ)) :
    1 ≤ twice n ∧ log n ≤ log (twice n) ∧ log (twice n) ≤ 3*log n := by
  have hp : 0 < (n:ℝ) := by linarith
  have h₂ := log_le_log (by norm_num : (0:ℝ)<2) hn
  have he : log (twice n) = log 2 + 2*log n := by
    rw [twice,log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat]
  exact ⟨by unfold twice; nlinarith,by linarith [logTwo],by linarith⟩

theorem rounded (hn : 2 ≤ (n:ℝ)) (he : 0 < ε) (hu : ε ≤ 1)
    (ht : stretch (twice n) ε ≤ 3*log n)
    (h : 2*(24*log n*exp 1) < ((n:ℝ)^(1/2:ℝ))^(1/2:ℝ)) :
    Flat n n n (fresh (twice n) ε) n (time n) (tolerance (twice n) ε) := by
  let x := twice n
  let k := 2*n^2
  let j := fresh x ε
  have hx : 1 ≤ x := (twice_large hn).1
  have hs := stretch_one x he hu
  have hl : 0 < log (n:ℝ) := log_pos (by linarith)
  have hd : 0 < n := Nat.cast_pos.mp (by linarith : 0 < (n:ℝ))
  have heq : (k:ℝ) = x := by simp [k,x,twice]
  have hw : k ≤ threshold (2^j) (tolerance x ε) := by
    apply le_trans _ (Nat.le_succ _)
    apply Nat.le_floor
    rw [heq,Nat.cast_pow,Nat.cast_ofNat]
    exact (toll hx he).2.2
  have hc : ((2^j:ℕ):ℝ) ≤ 24*log (n:ℝ)*k := by
    rw [heq,Nat.cast_pow,Nat.cast_ofNat]
    apply (width_cap (one_le_mul_of_one_le_of_one_le
      (show 1 ≤ 4*stretch x ε by linarith) hx)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by change stretch x ε ≤ _ at ht; linarith)
      (zero_le_one.trans hx)
  exact finite (by linarith) (tolerance_pos x he).le (by unfold k; positivity) hw
    (by positivity) hc (by rw [heq]; unfold x twice; linarith) h

theorem fair (he : 0 < ε) (hu : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Flat n n n (fresh (twice n) ε) n (time n)
      (tolerance (twice n) ε) := by
  have hh := slack (log_growth.upper.scale (show (0:ℝ)<24 by norm_num))
    (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [hh,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    eventually_log_ge (1/ε)] with n h hn hl
  exact rounded hn he hu (max_le (twice_large hn).2.2 (by linarith [show 0 < 1/ε by positivity])) h

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
