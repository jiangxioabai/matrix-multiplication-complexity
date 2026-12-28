import MatrixComplexityLean.SeedThinFieldGap
import MatrixComplexityLean.SeedThinInstance

/-! # Theorem 7.5, an equivalence with strict superquadratic matrix multiplication -/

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

def Separated := ∃ A K : ℝ, 0 < A ∧ A < 1 ∧ 0 < K ∧
  ∃ e, Shape e 1 A 1 K ∧ Sharp (realRules false) e .work 2 ∧
    ∃ t, 2 < t ∧ Sharp complexRules e .work t

theorem necessary (h : Separated) : 2 < rankOmega 1 1 1 := by
  obtain ⟨A,K,_,hs,_,e,he,_,t,ht,hh⟩ := h
  have hu := Rates.upper complexRules he
  rw [square_input hs.le,square_formula he.hk] at hu
  have hx := alpha_cap he.hk
  have hm := omega_le hx hs.le hx zero_le_one zero_le_one zero_le_one
  exact ((lt_max_iff.mp (ht.trans_le ((hh .worst _).mp
    (hu.achieves .worst).2))).resolve_left (lt_irrefl _)).trans_le hm

open Holomorphic
variable (hr : HardyCoordinates realOps) (ht : Link.NoRetraction)
    (hc : HardyCoordinates complexOps) (ho : LocalOpen) (hu : Hyperplane)
    (hi : Intersection) (hp : PositiveDual)
include hr ht hc ho hu hi hp

theorem gap_at_two (hw : 2 < rankOmega 1 1 1) :
    ∃ A K : ℝ, 0 < A ∧ A < 1 ∧ 0 < K ∧
      Shape (exampleShape A K) 1 A 1 K ∧
      (∀ n, ∃ j, (exampleShape A K n).s = 2^j) ∧
      ∀ e, Shape e 1 A 1 K → SplitRates e 2 (compression 1 A 1 K) := by
  obtain ⟨A,ha,hs,hw,hk⟩ := critical hp hw
  have h := sub_pos.mpr hw
  refine ⟨A,_,ha,hs,h,example_proof ha.le h.le,example_fair _ _,?_⟩
  intro e he
  simpa only [sub_sub_cancel] using compare hr ht hc ho hu hi hp ha hs hw h hk he

theorem equivalence : 2 < rankOmega 1 1 1 ↔ Separated := by
  refine ⟨fun hw => ?_,necessary⟩
  obtain ⟨A,K,ha,hs,hk,h,_,hh⟩ := gap_at_two hr ht hc ho hu hi hp hw
  have h₀ := hh _ h
  exact ⟨A,K,ha,hs,hk,_,h,h₀.unrestricted.total,_,h₀.strict,h₀.complex.total⟩

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
