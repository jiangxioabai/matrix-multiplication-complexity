import MatrixComplexityLean.ClippingExponents

/-! # From finite algorithms to all nonnegative powers of the three dimensions -/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping

open CircuitWork DeltaRule AsymptoticCosts Filter

variable {a b t : ℝ}

theorem plain_growth (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    Admissible (fun n => (plainBudget (dim b n) (dim t n) (dim a n):ℝ)) (P a b t) := by
  apply equal_outer_work (M := dim a) (P := fun n => dim b n * dim t n)
    ha (add_nonneg hb ht) (dim_growth ha)
  · simpa only [Nat.cast_mul] using (dim_growth hb).mul (dim_growth ht)
  · rintro rfl; simp
  · intro h
    have : b = 0 := by linarith
    have : t = 0 := by linarith
    subst b t; simp

theorem S_pair (ha : 0 ≤ a) (ht : 0 ≤ t) (b : ℝ) :
    b + (t+a) ≤ S a b t ∧ b + (min a t + min a t) ≤ S a b t := by
  obtain ⟨h₁,h₂⟩ := pair_le_omega (le_min ha ht) (ha.trans (le_max_left _ _))
  rw [min_add_max] at h₁
  unfold S
  constructor <;> linarith

theorem weights_growth (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    Admissible (fun n => (weightBudget (dim b n) (dim t n) (dim a n):ℝ)) (S a b t) := by
  have hk := le_min ha ht
  have hl : 0 ≤ max a t := ha.trans (le_max_left _ _)
  have hw := equal_outer_work (M := dim (min a t)) (P := dim (max a t)) hk hl
    (dim_growth hk) (dim_growth hl) (fun h => by simp [h]) (fun h => by simp [h])
  have hm := dim_growth hb
  obtain ⟨h₁,h₂⟩ := S_pair ha ht b
  have h₃ : b ≤ S a b t := by linarith
  have hu := (hm.upper.mul hw (by filter_upwards with n; positivity)).scale (by norm_num : (0:ℝ)<2)
  have hv := (((hm.mul ((dim_growth hk).mul (dim_growth hk))).upper.weaken h₂).scale
    (by norm_num : (0:ℝ)<2))
  have hc := (hm.upper.weaken h₃).scale (by norm_num : (0:ℝ)<3)
  apply ((hu.add hv).add hc).reduce
  filter_upwards [eventually_ge_atTop 1] with n hn
  unfold weightBudget
  rw [dim_min hn,dim_max hn,min_comm t a,max_comm t a]
  push_cast
  exact le_of_eq (by ring)

theorem upper_bounds (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    Admissible (plainCost a b t) (P a b t) ∧ Admissible (firstCost a b t) (S a b t) ∧
      Admissible (fullCost a b t) (max (P a b t) (S a b t)) := by
  have hp := plain_growth ha hb ht
  have hw := weights_growth ha hb ht
  have hm := dim_growth hb
  have h₁ := (S_pair ha ht b).1
  refine ⟨hp.reduce (Eventually.of_forall fun n => Nat.cast_le.mpr (algorithm_bounds _ _ _).1),?_,?_⟩
  · have hu := (((hm.mul (dim_growth ht)).upper.weaken (show b+t ≤ S a b t by linarith)).scale
      (by norm_num : (0:ℝ)<2))
    have hv := ((hm.upper.weaken (show b ≤ S a b t by linarith)).scale (by norm_num : (0:ℝ)<2))
    apply ((hw.add hu).add hv).reduce
    filter_upwards with n
    refine (Nat.cast_le (α := ℝ) |>.mpr (algorithm_bounds (dim b n) (dim t n) (dim a n)).2.1).trans_eq ?_
    unfold entryBudget
    push_cast
    ring
  · have hu := (hm.mul ((dim_growth ht).mul (dim_growth ha))).upper.weaken h₁
    apply (((hw.add hu).weaken (le_max_right _ _)).add (hp.weaken (le_max_left _ _))).reduce
    filter_upwards with n
    refine (Nat.cast_le (α := ℝ) |>.mpr (algorithm_bounds (dim b n) (dim t n) (dim a n)).2.2).trans_eq ?_
    simp [fullBudget]

end MatrixComplexity.PerExampleGradientClipping
