import MatrixComplexityLean.SeedPriceConstant
import MatrixComplexityLean.SeedPriceJoint
import MatrixComplexityLean.SeedPriceQuadratic
import MatrixComplexityLean.SeedPriceTapes
import MatrixComplexityLean.SeedPricePerfect

/-! # The lower side of both leading arithmetic constants for unrestricted probability spaces -/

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

theorem sharp (top : Link.NoRetraction) (he : 0 < ε) (hc : ε < c) (hc' : c ≤ 1)
    (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop,
      ∀ {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
        (D : Deck A ℝ n n n), Random D μ c ε → ∀ B W, 0 ≤ B → 0 ≤ W → Caps D μ B W →
          (c-ε)*n ≤ B ∧ (3*(c-ε)-δ)*(n:ℝ)^2 ≤ W := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (3/δ))] with n hn hn'
  intro A inst μ hp D h B W hb hw H
  obtain ⟨hg,ht⟩ := worst_mean top h hn hn he.le hc hb hw H
  refine ⟨hg,?_⟩
  rw [show (Deck.entries n n n:ℝ)=3*(n:ℝ)^2 by
    simp only [Deck.entries,Nat.cast_add,Nat.cast_mul]; ring] at ht
  have hd : (2*(n:ℝ)+1)*δ ≥ 3*(c-ε) := by linarith [(div_le_iff₀ hδ).mp hn']
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(n:ℝ)+1)
  linarith [mul_le_mul_of_nonneg_right hd (sq_nonneg (n:ℝ))]

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
