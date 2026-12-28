import MatrixComplexityLean.SeedFastProduct
import MatrixComplexityLean.NaturalWorkGrowth

/-! # Stability of the rectangular exponent under varying dimensions -/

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

variable {P D Q H X Y Z K G : ℝ} {f g j t : ℕ → ℝ}
variable {p d q k s : ℕ → ℕ}

theorem shift_bound (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : α ≤ x+δ) (hb : β ≤ y+δ) (hc : γ ≤ z+δ) (hd : 0 ≤ δ) :
    rankOmega α β γ ≤ rankOmega x y z + 3*δ := by
  apply (omega_le ha hb hc (by positivity) (by positivity) (by positivity)).trans
  refine (omega_block hx hy hz (le_add_of_nonneg_right hd)
    (le_add_of_nonneg_right hd) (le_add_of_nonneg_right hd)).trans_eq ?_
  ring

theorem vary (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y))
    (hj : Tendsto j atTop (𝓝 z)) (ha : ∀ᶠ n in atTop, 0 ≤ f n)
    (hb : ∀ᶠ n in atTop, 0 ≤ g n) (hc : ∀ᶠ n in atTop, 0 ≤ j n) :
    Tendsto (fun n => rankOmega (f n) (g n) (j n)) atTop (𝓝 (rankOmega x y z)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hd : 0 < ε/4 := by positivity
  filter_upwards [ha,hb,hc,(Metric.tendsto_nhds.mp hf _ hd),
    (Metric.tendsto_nhds.mp hg _ hd),(Metric.tendsto_nhds.mp hj _ hd)]
    with n ha hb hc hf hg hj
  rw [Real.dist_eq,abs_lt] at hf hg hj ⊢
  constructor
  · linarith [shift_bound ha hb hc (show x ≤ f n + ε/4 by linarith)
      (show y ≤ g n + ε/4 by linarith) (show z ≤ j n + ε/4 by linarith) hd.le]
  linarith [shift_bound hx hy hz (show f n ≤ x + ε/4 by linarith)
    (show g n ≤ y + ε/4 by linarith) (show j n ≤ z + ε/4 by linarith) hd.le]

def idx (f : ℕ → ℝ) (n : ℕ) := log (f n) / log (n:ℝ)

theorem idx_lim (h : PowerGrowth f x) : Tendsto (idx f) atTop (𝓝 x) :=
  tendsto_logRatio_of_upper_lower h.upper h.lower

theorem eventually_cast_one_lt : ∀ᶠ n : ℕ in atTop, 1 < (n:ℝ) :=
  (eventually_gt_atTop (1:ℕ)).mono fun n h => by exact_mod_cast h

theorem idx_ge (h : ∀ᶠ n in atTop, 1 ≤ f n) : ∀ᶠ n in atTop, 0 ≤ idx f n := by
  filter_upwards [h,eventually_cast_one_lt] with n h hn
  exact div_nonneg (log_nonneg h) (log_nonneg hn.le)

theorem idx_val (h : PowerGrowth f x) : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(idx f n) = f n := by
  filter_upwards [h.pos,eventually_cast_one_lt] with n hf hn
  rw [idx,Real.rpow_def_of_pos (zero_lt_one.trans hn),mul_comm,
    div_mul_cancel₀ _ (log_pos hn).ne',Real.exp_log hf]

theorem of_tendsto (h : Tendsto f atTop (𝓝 x))
    (he : ∀ᶠ n : ℕ in atTop, g n = (n:ℝ)^(f n)) : PowerGrowth g x := by
  refine PowerGrowth.iff_error.mpr ⟨fun n => f n-x,by simpa using h.sub_const x,?_⟩
  exact he.mono fun n h => by simpa using h

end Rates

end Machines

end MatrixComplexity.LimitedRandomness
