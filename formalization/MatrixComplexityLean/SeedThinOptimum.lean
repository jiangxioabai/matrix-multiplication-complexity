import MatrixComplexityLean.SeedThinStrategy
import MatrixComplexityLean.SeedThinBlend

/-! # Corollary 7.4, matching real prices on the proportional range -/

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
theorem loosen {ρ : Rules ℝ} (h : Rates.Joint ρ e G W) (hg : G ≤ X) (hw : W ≤ Y) :
    Rates.Joint ρ e X Y := by
  obtain ⟨g,t,hg',ht,hp⟩ := h
  exact ⟨g,t,hg'.weaken hg,ht.weaken hw,hp⟩

theorem real_upper (ρ : Rules ℝ) (ha : 0 < A) (hs : A < 1) (h : Shape e 1 A 1 K) :
    Rates.Joint ρ e (max (full A-K) (gramRate A)) (max 2 (max (full A-K) (gramRate A))) := by
  rcases le_total K (2*(1-A)) with hk|hk
  · obtain ⟨hr,hb⟩ := proportional ha hs h.hk hk
    exact loosen (thin_verifier ρ h hr).implements hb (max_le_max le_rfl hb)
  have hc : compression 1 A 1 K ≤ max (full A-K) (gramRate A) := by
    rw [square_formula h.hk]
    have he : alpha K ≤ A := max_le ha.le (by linarith)
    exact (omega_le he hs.le he ha.le zero_le_one ha.le).trans (le_max_right _ _)
  have h₀ := Rates.upper ρ h
  rw [square_input hs.le] at h₀
  exact loosen h₀ hc (max_le_max le_rfl hc)

variable (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
include hardy top

theorem price (h : Shape e 1 A 1 K) {b : Risk}
    (hx : Achievable (realRules false) e .gates b X) : full A-K ≤ X :=
  enum_lower h hx fun _ => real_event hardy top rfl _

theorem optimal_total (ha : 0 < A) (hs : A < 1) (h : Shape e 1 A 1 K)
    (hv : gramRate A ≤ max 2 (full A-K)) :
    Sharp (realRules false) e .work (max 2 (full A-K)) := by
  intro b X
  constructor
  · intro hx
    have he := access_rate real_smooth (R:=realRules false) rfl h hx
    rw [square_input hs.le] at he
    exact max_le he (price hardy top h hx.gates)
  intro hx
  exact ((real_upper (realRules false) ha hs h).achieves b).2.weaken
    ((max_le (le_max_left _ _) (max_le (le_max_right _ _) hv)).trans hx)

theorem optimal_both (ha : 0 < A) (hs : A < 1) (h : Shape e 1 A 1 K)
    (hv : K ≤ full A-gramRate A) :
    Exact (realRules false) e (full A-K) (max 2 (full A-K)) := by
  have hj := real_upper (realRules false) ha hs h
  rw [max_eq_left (show gramRate A ≤ full A-K by linarith)] at hj
  rw [← square_input hs.le]
  apply match_of_joint real_smooth rfl h _ fun _ _ => price hardy top h
  rwa [square_input hs.le]

theorem all_k (ha : 0 < A) (hs : A < 1) (h : Shape e 1 A 1 K) (hv : gramRate A ≤ 2) :
    Sharp (realRules false) e .work (max 2 (full A-K)) :=
  optimal_total hardy top ha hs h (hv.trans (le_max_left _ _))

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
