import MatrixComplexityLean.SeedThinOptimum
import MatrixComplexityLean.SeedThinFindShape
import MatrixComplexityLean.SeedAffineRates

/-! # The strict field gap for both resources and both notions of risk -/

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

structure SplitRates (e : ℕ → Setup) (R C : ℝ) : Prop where
  strict : R < C
  unrestricted : Exact (realRules false) e R R
  complex : Exact complexRules e C C
  affine : Restricted e C C

open Holomorphic
variable (hr : HardyCoordinates realOps) (ht : Link.NoRetraction)
    (hc : HardyCoordinates complexOps) (ho : LocalOpen) (hu : Hyperplane)
    (hi : Intersection) (hp : PositiveDual)
include hr ht hc ho hu hi hp

theorem compare (ha : 0 < A) (hs : A < 1) (hw : 2 < full A) (hk : 0 < K)
    (hk' : K ≤ margin A) (h : Shape e 1 A 1 K) :
    SplitRates e (full A-K) (compression 1 A 1 K) := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hk'
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₁
  have he := secant hp ha.le hw hk h₂
  have hs₁ : 2 ≤ full A-K := by linarith
  have hs₂ := hs₁.trans he.le
  have hm := optimal_both hr ht ha hs h h₄
  have hn := rectangular_complex hc ho hu hi h
  have hf := rectangular_affine hr ht h
  rw [max_eq_right hs₁] at hm
  rw [square_input hs.le,max_eq_right hs₂] at hn hf
  exact ⟨he,hm,hn,hf⟩

theorem small_positive (ha : 0 < A) (hs : A < 1) (hw : 2 < full A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ K : ℝ, 0 < K → K ≤ δ →
      ∀ e, Shape e 1 A 1 K → SplitRates e (full A-K) (compression 1 A 1 K) :=
  ⟨margin A,margin_pos ha hs hw,fun _ hk hk' _ => compare hr ht hc ho hu hi hp ha hs hw hk hk'⟩

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
