import MatrixComplexityLean.SeedThinCore

/-! # Powers of a fixed alphabet through the ceiling logarithm -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Thin
open Construction
open DeltaRule.RectangularRankPowerProgram Rates Real
variable {T A B D H V U Z X Y G K E W S J : ℝ} {f g h l v s : ℕ → ℕ}
    {e : ℕ → Setup} {C : Core}

theorem grows_mul (hf : Grows f X) (hg : Grows g Y) :
    Grows (fun n => f n*g n) (X+Y) := by simpa only [Grows,Nat.cast_mul] using! hf.mul hg

theorem grows_lt (hf : Grows f X) (hg : Grows g Y) (he : X < Y) :
    ∀ᶠ n in atTop, f n < g n := by
  filter_upwards [idx_lim hf |>.eventually_lt (idx_lim hg) he,idx_val hf,idx_val hg,
    eventually_cast_one_lt] with n hn hf hg ht
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [← hf,← hg]
  exact rpow_lt_rpow_of_exponent_lt ht hn

theorem level_rate {b : ℕ} (hb : 1 < b) : NatUpper (Nat.clog b) 0 :=
  NatUpper.digits.reduce (Eventually.of_forall fun n =>
    Nat.clog_mono (by decide : 1 < 2) hb (Nat.le_succ n))

theorem base_rate {b : ℕ} (hb : 1 < b) :
    Grows (fun n => b ^ Nat.clog b n) 1 := by
  have hg : Grows (fun n => n) 1 := by simpa using! side_growth (show (0:ℝ)≤1 by norm_num)
  refine hg.mono (hg.scale (show (0:ℝ) < b by exact_mod_cast (Nat.zero_lt_of_lt hb))) ?_ ?_
  · exact Eventually.of_forall fun n => Nat.cast_le.mpr (Nat.le_pow_clog hb n)
  filter_upwards [eventually_gt_atTop 1] with n hn
  have he : b ^ Nat.clog b n ≤ b*n := by
    have ho := Nat.pow_pred_clog_lt_self hb hn
    have hh := Nat.clog_pos hb hn
    calc
      _ = b * b ^ (Nat.clog b n - 1) := by rw [← pow_succ',Nat.sub_add_cancel hh]
      _ ≤ b*n := Nat.mul_le_mul_left _ ho.le
  exact_mod_cast he

def logRate (b a : ℕ) := log a / log b

theorem word_rate {b a : ℕ} (hb : 1 < b) (ha : 0 < a) :
    Grows (fun n => a ^ Nat.clog b n) (logRate b a) := by
  have h := (base_rate hb).rpow (logRate b a)
  have he : (b:ℝ)^logRate b a = a := by
    have hb' : (1:ℝ) < b := by exact_mod_cast hb
    rw [logRate,rpow_def_of_pos (by positivity),mul_comm,div_mul_cancel₀ _ (log_pos hb').ne',
      exp_log (by positivity)]
  have h1 (k : ℕ) : ((b^k:ℕ):ℝ)^logRate b a = ((a^k:ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_pow,← he,← rpow_natCast_mul (by positivity),mul_comm,
      rpow_mul_natCast (by positivity)]
  simpa only [h1,one_mul] using! h

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
