import MatrixComplexityLean.SeedPriceFair
import MatrixComplexityLean.SeedCoinFirstPrice

/-! # A worst-case fair-bit budget with a doubly logarithmic remainder -/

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

theorem logFour : lg 4 = 2 := by
  rw [show (4:ℝ) = 2*2 by norm_num,lg,log_mul (by norm_num) (by norm_num)]
  field_simp [logTwo.ne']
  ring

theorem lgProduct (hx : 0 < x) (hy : 0 < y) : lg (x*y) = lg x + lg y := by
  rw [lg,lg,lg,log_mul hx.ne' hy.ne',add_div]

def digitCap (n : ℕ) := 2*lg n + 2*lg (log n) + 11

theorem cap (hn : 2 ≤ (n:ℝ)) (he : 0 < ε) (hu : ε ≤ 1)
    (hl : 1/ε ≤ log (n:ℝ)) :
    (short (twice n) ε:ℝ)+fresh (twice n) ε ≤ digitCap n := by
  let s := stretch (twice n) ε
  have hs : 1 ≤ s := stretch_one _ he hu
  have hp : 0 < s := by linarith
  have h₁ : 0 < (n:ℝ) := by linarith
  have h₂ : 0 < log (n:ℝ) := log_pos (by linarith)
  have h₃ : s ≤ 4*log n := max_le (by linarith [(twice_large hn).2.2]) (by linarith)
  have h₄ := lg_mono hp h₃
  rw [lgProduct (by norm_num) h₂,logFour] at h₄
  have h₅ : lg (twice n) = 1+2*lg n := by
    rw [twice,lgProduct (by norm_num) (by positivity),lg,lg,lg,log_pow,Nat.cast_ofNat,
      div_self logTwo.ne',mul_div_assoc]
  apply (add_le_add (width_le (show 1 ≤ 4*s by linarith))
    (fresh_le (twice_large hn).1 he hu)).trans
  change lg (4*s)+1 + (lg (twice n)+lg s+3) ≤ digitCap n
  rw [lgProduct (by norm_num) hp,logFour,h₅,digitCap]
  linarith

theorem tolerate (hn : 2 ≤ (n:ℝ)) (he : 0 < ε) (hδ : 0 < δ)
    (hl : 1/δ ≤ log (n:ℝ)) : 3*tolerance (twice n) ε ≤ δ := by
  have hs : 1/δ ≤ stretch (twice n) ε := hl.trans
    ((twice_large hn).2.1.trans (le_max_left _ _))
  have hp : 0 < stretch (twice n) ε := lt_max_of_lt_right (by positivity)
  rw [tolerance,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith [(div_le_iff₀ hδ).mp hs]

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
