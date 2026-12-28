import MatrixComplexityLean.SeedPriceFixedSize

/-! # One family attaining the perfect-completeness seed constant -/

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

def count (n : ℕ) (ε : ℝ) := sInf {s | eligible n ε s}

theorem count_bound (he : 0 < ε) (hu : ε ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, eligible n ε (count n ε) ∧ ε*count n ε ≤ (1+δ)*(n:ℝ)^2 := by
  have hz : 0 < 1/ε+1 := by positivity
  have hs := slack (PowerGrowth.const hz).upper (show 0 < δ/(2+δ) by positivity)
  filter_upwards [hs,Rates.eventually_cast_one_lt,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4/δ))] with n h hn hn'
  obtain ⟨s,hs,hh⟩ := nearCount hn.le hδ he hu hn' h
  have hm : s ∈ {s | eligible n ε s} := hs
  exact ⟨Nat.sInf_mem ⟨s,hm⟩,(mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.sInf_le hm)) he.le).trans hh⟩

theorem perfect (he : 0 < ε) (hu : ε < 1) :
    ∃ S : ℕ → ℕ, Tendsto (fun n => ε*S n/(n:ℝ)^2) atTop (𝓝 1) ∧
      ∀ δ > (0:ℝ), ∀ᶠ n in atTop, (time n:ℝ) ≤ (3+δ)*(n:ℝ)^2 ∧
        ∃ h : NeZero (S n), @Fixed n (S n) h ε := by
  refine ⟨fun n => count n ε,?_,fun δ hδ => ?_⟩
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [count_bound he hu.le (half_pos hδ),eventually_gt_atTop (0:ℕ)]
      with n h hn
    have hd : 0 < (n:ℝ)^2 := by positivity
    rw [Real.dist_eq,abs_lt]
    constructor
    · linarith [(one_le_div hd).mpr h.1.1]
    linarith [(div_le_iff₀ hd).mpr h.2]
  filter_upwards [count_bound he hu.le hδ,time_le hδ] with n h ht
  exact ⟨ht,h.1.2⟩

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
