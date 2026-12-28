import MatrixComplexityLean.SeedThinSecant

/-! # An interior shape at which the real total exponent reaches two -/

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

theorem full_continuous (ha : 0 ≤ A) : ContinuousOn full (Icc A B) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε he
  refine ⟨ε,he,?_⟩
  intro a ha' h
  rw [Real.dist_eq,abs_lt] at h ⊢
  have hu := ha.trans ha'.1
  have hv := ha.trans hb.1
  unfold full
  rcases le_total a b with hab|hab
  · have he := omega_block zero_le_one hu zero_le_one le_rfl hab le_rfl
    have hl := omega_le le_rfl hab le_rfl zero_le_one hv zero_le_one
    constructor <;> linarith
  have he := omega_block zero_le_one hv zero_le_one le_rfl hab le_rfl
  have hl := omega_le le_rfl hab le_rfl zero_le_one hu zero_le_one
  constructor <;> linarith

def margin (A : ℝ) := min (min (full A-2) (full A-gramRate A)) (2*(1-A))

theorem margin_pos (hs : 0 < A) (ht : A < 1) (hw : 2 < full A) : 0 < margin A :=
  lt_min (lt_min (by linarith)
    (by linarith [gap_gram hs.le ht.le,sq_pos_of_pos (sub_pos.mpr ht)])) (by linarith)

theorem critical (hp : PositiveDual) (hw : 2 < rankOmega 1 1 1) :
    ∃ A, 0 < A ∧ A < 1 ∧ 2 < full A ∧ full A-2 ≤ margin A := by
  obtain ⟨t,ht,hu,h₀⟩ := hp
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt hu (show 3-rankOmega 1 1 1 < 1 by linarith))
  obtain ⟨ht',hh⟩ := max_lt_iff.mp hb
  have hb₀ := ht.trans ht'
  have hb₁ : 2 < full b := by
    unfold full
    linarith [omega_block zero_le_one hb₀.le zero_le_one le_rfl hb'.le le_rfl]
  obtain ⟨w,hw₀,hw₁⟩ := exists_between (lt_min hb₁
    (show 2 < 2+(1-b)^2 by linarith [sq_pos_of_pos (sub_pos.mpr hb')]))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hw₁
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc ht'.le (full_continuous ht.le)
    (show w ∈ Icc (full t) (full b) from ⟨h₀.trans hw₀.le,h₁.le⟩)
  have ha' := ht.trans_le ha.1
  have hu' := ha.2.trans_lt hb'
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr hb'.le) (sub_le_sub_left ha.2 1) 2
  refine ⟨a,ha',hu',by linarith,le_min (le_min le_rfl ?_) ?_⟩
  · linarith [gap_gram ha'.le hu'.le]
  nlinarith [ha.2]

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
