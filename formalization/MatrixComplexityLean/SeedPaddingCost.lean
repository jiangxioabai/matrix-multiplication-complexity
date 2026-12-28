import MatrixComplexityLean.SeedBalancedSizes

/-! # Padded lengths and the precise compression exponents -/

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

theorem padded (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) :
    p ≤ pieces p q k * length p q k ∧ pieces p q k * length p q k ≤ 3*p := by
  let X := width p q k
  have hx : 1 ≤ X := width_one hp hq hk
  have hx' := zero_lt_one.trans_le hx
  have hs : 1 ≤ (p:ℝ)/X := (one_le_div hx').mpr (width_le hp hq hk)
  have ha : 1 ≤ (pieces p q k:ℝ) := Nat.one_le_cast.mpr (Nat.le_floor (by simpa using hs))
  have hf : (pieces p q k:ℝ) ≤ p/X := Nat.floor_le (zero_le_one.trans hs)
  have he : (p:ℝ)/X ≤ 2*pieces p q k := by
    have h : (p:ℝ)/X < pieces p q k + (1:ℝ) := Nat.lt_floor_add_one _
    linarith
  have hl : 2*X ≤ (length p q k : ℝ) := Nat.le_ceil _
  have hu : (length p q k : ℝ) < 2*X+1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*X)
  have h1 := (div_le_iff₀ hx').mp he
  have h2 := (le_div_iff₀ hx').mp hf
  constructor
  · exact_mod_cast (show (p:ℝ) ≤ (pieces p q k:ℝ)*length p q k by nlinarith)
  exact_mod_cast (show (pieces p q k:ℝ)*length p q k ≤ 3*(p:ℝ) by nlinarith)

theorem width_power (p q k : ℕ) (hn : 1 < (n:ℝ)) :
    width p q k = (n:ℝ)^LimitedRandomness.cut ((log p)/log n) ((log q)/log n)
      ((log (target p q k))/log n) := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hn),← cut_scaled (log_nonneg hn.le)]
  simp only [mul_div_cancel₀ _ (log_pos hn).ne',width]

variable {P D Q H X Y Z K G : ℝ} {f g j t : ℕ → ℝ}
variable {p d q k s : ℕ → ℕ}

theorem length_rate (hp : Grows p P) (hq : Grows q Q) (hk : Grows k K) :
    Grows (fun n => length (p n) (q n) (k n)) (LimitedRandomness.cut P Q (area P Q K)) := by
  have hw : PowerGrowth (fun n => width (p n) (q n) (k n))
      (LimitedRandomness.cut P Q (area P Q K)) :=
    of_tendsto (cut_lim (idx_lim hp) (idx_lim hq) (idx_lim (target_rate hp hq hk)))
      (eventually_cast_one_lt.mono fun _ hn => width_power _ _ _ hn)
  apply (hw.scale (show (0:ℝ)<2 by norm_num)).ceil
  filter_upwards [hp.pos,hq.pos,hk.pos] with n hp hq hk
  linarith [width_one (Nat.cast_pos.mp hp) (Nat.cast_pos.mp hq) (Nat.cast_pos.mp hk)]

theorem padded_upper (hp : Grows p P) (hq : Grows q Q) (hk : Grows k K) :
    NatUpper (fun n => pieces (p n) (q n) (k n)*length (p n) (q n) (k n)) P := by
  apply (NatUpper.scale (f:=p) 3 hp.upper).reduce
  filter_upwards [hp.pos,hq.pos,hk.pos] with n hp hq hk
  exact (padded (Nat.cast_pos.mp hp) (Nat.cast_pos.mp hq) (Nat.cast_pos.mp hk)).2

end Rates

end Machines

end MatrixComplexity.LimitedRandomness
