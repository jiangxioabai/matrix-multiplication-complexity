import MatrixComplexityLean.SeedThinNonlinear
import MatrixComplexityLean.SeedThinLinear

/-! # Pricing both passes and all equality comparisons -/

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

namespace Scales
variable (H₀ : Scales e C l s v A K Y B D ε)
include H₀

theorem encoded (hf : NatUpper f (1+7*ε)) (k : ℕ) :
    NatUpper (fun n => encWork (f n) (C.d (l n) (v n)) (f n)
      ((digitBook k (l n)).bitsAt (bits (e n).s))) (2+15*ε) := by
  apply (encode_rate hf H₀.d hf (H₀.digit_rate _)).weaken
  unfold Rates.input
  apply max_le
  · apply max_le <;> linarith [H₀.slack,H₀.regime.lt]
  linarith [H₀.slack]

theorem totalCost :
    NatUpper (fun n => C.cost (l n) (s n) (v n) (bits (e n).s)+2)
      (max 2 (bound A K Y B D)+15*ε) := by
  have h : NatUpper (fun n => (C.a*C.z)^l n*s n) (1+7*ε) := by
    simp_rw [← Core.low_eq]
    exact H₀.low.weaken (by linarith [H₀.regime.top,H₀.slack])
  have h₂ := add_le_add_left (le_max_left 2 (bound A K Y B D)) (15*ε)
  have h₃ := add_le_add_left (le_max_right 2 (bound A K Y B D)) (15*ε)
  have h₁ := (H₀.encoded H₀.total C.t).weaken h₂
  have h₄ := (H₀.encoded h (C.a*C.z)).weaken h₂
  have hg := ((H₀.edgeCount.right 2).add
    ((H₀.gram.add H₀.gram).add (H₀.midCount.right 2))).weaken h₃
  have hm := ((H₀.main.add (H₀.outCount.right 2)).add
    ((H₀.extra.add H₀.extra).add (H₀.dotCount.right 2))).weaken h₃
  have hc (j : ℕ) := (NatUpper.const j).weaken
    (show 0 ≤ max 2 (bound A K Y B D)+15*ε by linarith [H₀.slack])
  exact ((h₁.add (h₄.add (hg.add (hc 1)))).add
    (h₁.add ((H₀.linear.weaken h₂).add (hm.add (hc 1))))).add (hc 2)
end Scales

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
