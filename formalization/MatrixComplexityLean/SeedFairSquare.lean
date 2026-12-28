import MatrixComplexityLean.SeedFairBudget

/-! # Square real products with an explicit fair-bit budget -/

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
variable {F : Type} [RCLike F] {R : Rules F} {e : ℕ → Setup}
    {P D Q H X Y Z K G B : ℝ}
    {u : Use} {b : Risk}


variable {j : ℕ → ℕ}

theorem square_bits (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hs : ∀ᶠ n in atTop, (e n).p=n ∧ (e n).d=n ∧ (e n).q=n ∧ (e n).s=2^j n)
    (h : Tendsto (fun n => (j n:ℝ)/Coin.lg n) atTop (𝓝 K))
    (he : PowerGrowth (fun n => (e n).ε) (-β))
    (hg : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ (e n).c-(e n).ε) :
    let α := alpha (max 0 (K-β))
    Exact (realRules false) e (rankOmega α 1 α) (max 2 (rankOmega α 1 α)) :=
  square hardy top (bit_shape hs h he hg)

theorem square_fixed_bits (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hK : 0 ≤ K) (hε : 0 < ε)
    (hs : ∀ᶠ n in atTop, (e n).p=n ∧ (e n).d=n ∧ (e n).q=n ∧ (e n).s=2^j n)
    (h : Tendsto (fun n => (j n:ℝ)/Coin.lg n) atTop (𝓝 K))
    (he : ∀ᶠ n in atTop, (e n).ε=ε)
    (hg : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ (e n).c-(e n).ε) :
    Exact (realRules false) e (rankOmega (alpha K) 1 (alpha K))
      (max 2 (rankOmega (alpha K) 1 (alpha K))) := by
  have hp : PowerGrowth (fun n => (e n).ε) (-(0:ℝ)) := by
    rw [neg_zero]
    apply (PowerGrowth.const hε).mono (PowerGrowth.const hε) <;>
      filter_upwards [he] with n hn <;> simp [hn]
  simpa only [sub_zero,max_eq_right hK] using square_bits hardy top hs h hp hg

end Rates

end Machines

end MatrixComplexity.LimitedRandomness
