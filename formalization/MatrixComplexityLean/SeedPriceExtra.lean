import MatrixComplexityLean.SeedPriceGroupedTest
import MatrixComplexityLean.SeedCoinLogRate

/-! # The arithmetic cost has leading coefficient three -/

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

theorem extra_rate {f : ℕ → ℕ} (h : NatUpper f x) :
    NatUpper (fun n => Can.extra (f n)) x :=
  h.times (((Rates.bits_rate h).scale 2).add (NatUpper.const 1))

theorem overhead_rate : NatUpper (fun n => overhead n (alphabet n)) (1+1/2) := by
  have hn : NatUpper (fun n => n) 1 := PowerGrowth.nat.upper
  have hl : NatUpper alphabet (1/2) := NatUpper.scale 2
    (f:=side (1/2)) (side_growth (by norm_num)).upper
  exact ((((hn.mul (extra_rate hl)).scale 2).add
    ((extra_rate (hl.mul hl)).weaken (by norm_num))).add
      ((hn.scale 2).weaken (by norm_num))).add ((NatUpper.const 1).weaken (by norm_num))

theorem time_le (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (time n:ℝ) ≤ (3+δ)*(n:ℝ)^2 := by
  filter_upwards [Coin.dominates (Y:=2) overhead_rate (by norm_num) hδ] with n hn
  rw [time,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [Real.rpow_two] at hn
  linarith [Nat.cast_nonneg (α:=ℝ) (overhead n (alphabet n))]

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
