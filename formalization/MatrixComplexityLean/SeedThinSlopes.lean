import MatrixComplexityLean.SeedThinRound

/-! # Matrix multiplication and flattening bounds with common slack -/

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
variable (h : Scales e C l s v A K Y B D ε)

theorem factor (h : Scales e C l s v A K Y B D ε) :
    NatUpper (fun n => C.a^l n * C.d (l n) (v n)) (B+A+4*ε) :=
  (h.a.mul h.d).weaken (by linarith)

theorem palette (h : Scales e C l s v A K Y B D ε) :
    NatUpper (fun n => C.palette (l n)) 0 :=
  (h.depth.add (NatUpper.const 1)).pow _

theorem gram (h : Scales e C l s v A K Y B D ε) :
    NatUpper (fun n => C.gram (l n) (s n) (v n)) (bound A K Y B D+15*ε) := by
  have ha := h.regime.pos.le
  have hx : 0 ≤ 1-K/2 := by linarith [h.regime.high]
  have he := h.slack
  exact (product_rate h.d h.outer h.d (by positivity) (by positivity) (by positivity)).weaken
    ((shift_bound ha hx ha (δ:=5*ε) (by linarith) (by linarith) (by linarith)
      (by positivity)).trans (by linarith [show rankOmega A (1-K/2) A ≤ bound A K Y B D from (le_max_right _ _).trans (le_max_left _ _)]))

theorem main (h : Scales e C l s v A K Y B D ε) :
    NatUpper (fun n => C.main (l n) (s n) (v n)) (bound A K Y B D+15*ε) := by
  have hu := sub_nonneg.mpr h.regime.byCap
  have hv := sub_nonneg.mpr h.regime.ca
  have he := h.slack
  apply (product_rate h.u h.small h.u (by positivity) (by positivity) (by positivity)).weaken
  apply (shift_bound hu hv hu (δ:=5*ε) (by linarith) (by linarith) (by linarith)
    (by positivity)).trans
  linarith [show rankOmega (Y-B) (A-D) (Y-B) ≤ bound A K Y B D from
    (le_max_left _ _).trans (le_max_left _ _)]

theorem extra (h : Scales e C l s v A K Y B D ε) :
    NatUpper (fun n => C.extra (l n) (s n) (v n)) (bound A K Y B D+15*ε) := by
  have hu := sub_nonneg.mpr h.regime.byCap
  have hv := sub_nonneg.mpr h.regime.ca
  have hw := add_nonneg h.regime.b h.regime.pos.le
  have he := h.slack
  apply (product_rate h.small h.u h.factor (by positivity) (by positivity) (by positivity)).weaken
  apply (shift_bound hv hu hw (δ:=5*ε) (by linarith) (by linarith) (by linarith)
    (by positivity)).trans
  linarith [show rankOmega (A-D) (Y-B) (B+A) ≤ bound A K Y B D from le_max_right _ _]
end Scales

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
