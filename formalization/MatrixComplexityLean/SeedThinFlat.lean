import MatrixComplexityLean.SeedThinRound

/-! # The three ranks cover every nonlinear output size -/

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

structure Room (A K Y B D G : ℝ) : Prop where
  outer : 1-K/2+(1-K/2) ≤ G
  mid : A + A ≤ G
  small : (Y-B)+(A-D) ≤ G
  square : (Y-B)+(Y-B) ≤ G
  long : B + (A + (Y-B)) ≤ G
  dot : (A-D) + (B+A) ≤ G
  pos : 0 ≤ G
  fit : B+A ≤ Y

theorem Regime.covers (h : Regime A K Y B D) : Room A K Y B D (bound A K Y B D) := by
  have hu := sub_nonneg.mpr h.byCap
  have hv := sub_nonneg.mpr h.ca
  have hw := add_nonneg h.b h.pos.le
  have hx : 0 ≤ 1-K/2 := by linarith [h.high,h.pos]
  have h₁ : rankOmega (Y-B) (A-D) (Y-B) ≤ bound A K Y B D :=
    (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : rankOmega A (1-K/2) A ≤ bound A K Y B D :=
    (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : rankOmega (A-D) (Y-B) (B+A) ≤ bound A K Y B D := le_max_right _ _
  have hl := (omega_pairs hu hv hu).2.2.trans h₁
  exact ⟨by linarith [h.room.2.1],(omega_pairs h.pos.le hx h.pos.le).2.2.trans h₂,
    (omega_pairs hu hv hu).1.trans h₁,hl,by linarith [(omega_pairs hv hu hw).2.1.trans h₃],
    (omega_pairs hv hu hw).2.2.trans h₃,(omega_nonneg hu hv hu).trans h₁,
    by linarith [h.high,h.room.2.1]⟩

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
