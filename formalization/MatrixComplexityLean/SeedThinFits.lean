import MatrixComplexityLean.SeedThinLogLimits

/-! # Two strict capacity inequalities suffice for an implementable base -/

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

structure Fits (e : ℕ → Setup) (C : Core) (l : ℕ → ℕ) (T A B Z : ℝ) : Prop where
  depth : NatUpper l 0
  outer : Grows (fun n => C.t ^ l n) T
  rows : Grows (fun n => C.a ^ l n) A
  mid : Grows (fun n => C.b ^ l n) B
  split : Grows (fun n => C.z ^ l n) Z
  rank : ∃ R, NatUpper (fun n => C.r ^ l n) R
  norm : ∀ᶠ n in atTop, C.normReq ^ l n ≤ (e n).need
  inner : ∀ᶠ n in atTop, C.innerReq ^ l n ≤ (e n).need

def nearFits (e : ℕ → Setup) (T A B Z ε : ℝ) :=
  ∃ (C : Core) (l : ℕ → ℕ) (t a b z : ℝ), Fits e C l t a b z ∧
    (T-ε ≤ t ∧ t ≤ T+ε) ∧ (A-ε ≤ a ∧ a ≤ A+ε) ∧
    (B-ε ≤ b ∧ b ≤ B+ε) ∧ (Z-ε ≤ z ∧ z ≤ Z+ε)

theorem choose_base (hk : Grows (fun n => (e n).need) K)
    (ht : 0 ≤ T) (ha : 0 ≤ A) (hb : 0 ≤ B) (hz : 0 ≤ Z)
    (hn : 2*T+2*(A+Z) < K) (hi : 2*T+rankOmega A B A < K)
    (he : 0 < ε) : nearFits e T A B Z ε := by
  let b (n : ℕ) : Core := ⟨side T n,side A n,side B n,side Z n⟩
  have h₁ := side_growth ht
  have h₂ := side_growth ha
  have h₃ := side_growth hb
  have h₄ := side_growth hz
  have h₅ : Grows (fun n => (b n).r) (rankOmega A B A) := weighted_growth ha hb ha
  have hd : NatUpper (fun n => (2*(b n).t+1)^2) (2*T) :=
    square_limit (double_limit (f:=side T) h₁.upper ht 2)
  have hq : NatUpper (fun n => (b n).normReq) (2*T+2*(A+Z)) := hd.mul
    (square_limit (double_limit ((NatUpper.mul (f:=side A) (g:=side Z) h₂.upper h₄.upper))
      (by positivity) 2))
  have hu : NatUpper (fun n => (b n).innerReq) (2*T+rankOmega A B A) := hd.mul
    (double_limit (f:=fun n => (b n).r) h₅.upper (growing_nat h₅) 3)
  obtain ⟨n,hn',t,a,b',z,r,q,u⟩ := ((eventually_gt_atTop 1).and
    ((approx_log h₁ he).and ((approx_log h₂ he).and ((approx_log h₃ he).and
      ((approx_log h₄ he).and ((h₅.pos).and ((upper_log (by positivity) hq hn).and
        (upper_log (add_nonneg (by positivity) (growing_nat h₅)) hu hi)))))))).exists
  refine ⟨b n,Nat.clog n,_,_,_,_,⟨level_rate hn',word_rate hn' t.2.2,word_rate hn' a.2.2,
    word_rate hn' b'.2.2,word_rate hn' z.2.2,⟨_,(word_rate hn' (Nat.cast_pos.mp r)).upper⟩,?_,?_⟩,
    ⟨t.1.le,t.2.1.le⟩,⟨a.1.le,a.2.1.le⟩,⟨b'.1.le,b'.2.1.le⟩,⟨z.1.le,z.2.1.le⟩⟩
  · exact (grows_lt (word_rate hn' (a:=(b n).normReq) (by unfold Core.normReq; positivity))
      hk q).mono fun _ h => h.le
  exact (grows_lt (word_rate hn' (a:=(b n).innerReq) (by unfold Core.innerReq; positivity))
    hk u).mono fun _ h => h.le

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
