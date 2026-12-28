import MatrixComplexityLean.SeedCoinSorted

/-! # Continuity and strict decrease of the arithmetic price on the active interval -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Coin
open Deck Construction Rates Real
open DeltaRule.RectangularRankPowerProgram
variable {a b c t u x y z η B D E G H J K M S T U V W X Y Z : ℝ}
    {s t₀ : Finset A} {f : A → ℕ}
variable {e w g : ℕ → ℝ} {j₀ : ℕ → ℕ}

def cost (K : ℝ) := rankOmega (alpha K) 1 (alpha K)

theorem cost_zero : cost 0 = rankOmega 1 1 1 := by simp [cost,alpha]
theorem cost_end : cost 2 = 1 := (linear_gate (by norm_num)).mpr le_rfl

theorem smaller_cost (hx : 0 ≤ x) (hy : y ≤ 2) (h : x < y) :
    cost y < cost x := by
  have h₁ : 0 ≤ alpha y := le_max_left _ _
  have h₂ : alpha y < alpha x := by
    unfold alpha
    rw [max_eq_right (by linarith : 0 ≤ 1-y/2),max_eq_right (by linarith : 0 ≤ 1-x/2)]
    linarith
  have hp := h₁.trans_lt h₂
  have he : 1 < cost x := lt_of_lt_of_le (by linarith : 1 < 1+alpha x) (interpolate hx).1
  let t := alpha y / alpha x
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : t < 1 := (div_lt_one hp).mpr h₂
  have hs := omega_convex hp.le zero_le_one hp.le (le_refl 0) zero_le_one
    (le_refl 0) ht (sub_nonneg.mpr hu.le)
  rw [show t*alpha x+(1-t)*0 = alpha y by simp [t,hp.ne'],
    show t*1+(1-t)*1 = 1 by ring] at hs
  have hl : rankOmega 0 1 0 ≤ 1 := by
    simpa using omega_le_of_upper (weighted_entrywise (le_refl 0) zero_le_one (le_refl 0))
  apply hs.trans_lt
  change t*cost x + (1-t)*_ < _
  nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu.le)]

theorem cost_block (hx : 0 ≤ x) (hy : y ≤ 2) (h : x ≤ y) :
    cost x ≤ cost y+(y-x) := by
  have h₁ : 0 ≤ 1-y/2 := by linarith
  have h₂ : 0 ≤ 1-x/2 := by linarith
  have h₃ : 1-y/2 ≤ 1-x/2 := by linarith
  unfold cost alpha
  rw [max_eq_right h₁,max_eq_right h₂]
  linarith [omega_block h₁ zero_le_one h₁ h₃ le_rfl h₃]

theorem continuous_cost : ContinuousOn cost (Icc 0 2) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε he
  refine ⟨ε,he,?_⟩
  intro a ha h
  rw [Real.dist_eq,abs_lt] at h ⊢
  rcases lt_trichotomy a b with hab|rfl|hab
  · constructor <;> linarith [cost_block ha.1 hb.2 hab.le,smaller_cost ha.1 hb.2 hab]
  · constructor <;> linarith
  constructor <;> linarith [cost_block hb.1 ha.2 hab.le,smaller_cost hb.1 ha.2 hab]

theorem inverse (hl : 1 ≤ G) (hu : G < rankOmega 1 1 1) :
    ∃! K, K ∈ Ioc (0:ℝ) 2 ∧ cost K = G := by
  obtain ⟨K,hK,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 2) continuous_cost
    (show G ∈ Icc (cost 2) (cost 0) by rw [cost_end,cost_zero]; exact ⟨hl,hu.le⟩)
  have hp : 0 < K := hK.1.lt_of_ne fun hh => by rw [← hh,cost_zero] at he; linarith
  refine ⟨K,⟨⟨hp,hK.2⟩,he⟩,?_⟩
  rintro y ⟨hy,he'⟩
  rcases lt_trichotomy y K with h|h|h
  · linarith [smaller_cost hy.1.le hK.2 h]
  · exact h
  linarith [smaller_cost hK.1 hy.2 h]

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
