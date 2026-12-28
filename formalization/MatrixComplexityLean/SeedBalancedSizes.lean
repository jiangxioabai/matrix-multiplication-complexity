import MatrixComplexityLean.SeedWorkRate

/-! # Rounding balanced real outer dimensions without exceeding the seed threshold -/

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

def width (p q k : ℕ) := exp (LimitedRandomness.cut (log p) (log q) (log (target p q k)))
def pieces (p q k : ℕ) := ⌊(p:ℝ)/width p q k⌋₊
def length (p q k : ℕ) := ⌈2*width p q k⌉₊

theorem width_one (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) :
    1 ≤ width p q k :=
  one_le_exp (cut_pos (log_nonneg (by exact_mod_cast hp))
    (log_nonneg (by exact_mod_cast target_pos hp hq hk)))

theorem target_small (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) :
    log (target p q k) ≤ log p + log q := by
  rw [← log_mul (by positivity) (by positivity),← Nat.cast_mul]
  apply log_le_log (Nat.cast_pos.mpr (target_pos hp hq hk))
  exact Nat.cast_le.mpr ((target_le hk).mpr (Nat.le_mul_of_pos_left _ hk))

theorem width_le (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) :
    width p q k ≤ p := by
  have ht := cut_cap (target_small hp hq hk)
  exact (exp_le_exp.mpr ht).trans_eq (exp_log (by positivity))

theorem width_prod (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) :
    width p q k * width q p k = target p q k := by
  unfold width
  rw [show target q p k = target p q k by simp only [target,mul_comm (q:ℝ)],
    ← exp_add,cut_sum (target_small hp hq hk),exp_log (Nat.cast_pos.mpr (target_pos hp hq hk))]

theorem pieces_fit (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) :
    pieces p q k * pieces q p k ≤ k := by
  have hx := zero_lt_one.trans_le (width_one hp hq hk)
  have hy := zero_lt_one.trans_le (width_one hq hp hk)
  have ht : p*q ≤ k*(target p q k) := (target_le hk).mp le_rfl
  refine Nat.cast_le (α:=ℝ) |>.mp ?_
  rw [Nat.cast_mul]
  apply (mul_le_mul (Nat.floor_le (show 0 ≤ (p:ℝ)/width p q k by positivity))
    (Nat.floor_le (show 0 ≤ (q:ℝ)/width q p k by positivity)) (by positivity) (by positivity)).trans
  rw [div_mul_div_comm,width_prod hp hq hk,div_le_iff₀ (Nat.cast_pos.mpr (target_pos hp hq hk))]
  exact_mod_cast ht

end Rates

end Machines

end MatrixComplexity.LimitedRandomness
