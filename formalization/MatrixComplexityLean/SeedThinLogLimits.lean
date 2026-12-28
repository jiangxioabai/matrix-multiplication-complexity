import MatrixComplexityLean.SeedThinRepetition

/-! # Choosing the fixed base before taking the number of tensor factors to infinity -/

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

theorem approx_log (hf : Grows f X) (he : 0 < ε) :
    ∀ᶠ n in atTop, X-ε < logRate n (f n) ∧ logRate n (f n) < X+ε ∧ 0 < f n := by
  filter_upwards [(idx_lim hf).eventually (Ioo_mem_nhds (sub_lt_self X he)
    (lt_add_of_pos_right X he)),hf.pos] with n hn hp
  exact ⟨hn.1,hn.2,Nat.cast_pos.mp hp⟩

theorem upper_log (hx : 0 ≤ X) (hf : NatUpper f X) (he : X < Y) :
    ∀ᶠ n in atTop, logRate n (f n) < Y := by
  filter_upwards [eventually_le_rpow_of_admissible hf (half_pos (sub_pos.mpr he)),
    eventually_cast_one_lt] with n hn ht
  have h1 := log_pos ht
  rw [logRate,div_lt_iff₀ h1]
  by_cases ho : f n = 0
  · simp [ho]; exact mul_pos (lt_of_le_of_lt hx he) h1
  have hl := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ho)) hn
  rw [log_rpow (by positivity)] at hl
  exact hl.trans_lt (mul_lt_mul_of_pos_right (by linarith) h1)

theorem double_limit (hf : NatUpper f X) (hx : 0 ≤ X) (a : ℕ) :
    NatUpper (fun n => a*f n+1) X :=
  (hf.scale a).add ((NatUpper.const _).weaken hx)

theorem square_limit (hf : NatUpper f X) :
    NatUpper (fun n => f n ^ 2) (2*X) := by simpa only [two_mul,sq] using! hf.mul hf

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
