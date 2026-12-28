import MatrixComplexityLean.ClippingPowerLower
import MatrixComplexityLean.ClippingUpperGrowth

/-!
# Sharp lower bounds and matching exponents

The marked-entry argument applies to a tree whose correctness or path
budget is promised only on the strictly clipped inputs. For width one
we instead use the neutral region of the full problem.
-/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping

open CircuitWork DeltaRule AsymptoticCosts Filter Set

variable {a b t : ℝ}

theorem zero_outer (hb : 0 ≤ b) (ht : 0 ≤ t) :
    P 0 b t = b+t ∧ S 0 b t = b+t := by
  simp [P,S,min_eq_left ht,max_eq_right ht,rankOmega_outer_zero (add_nonneg hb ht),
    rankOmega_outer_zero ht]

theorem zero_tokens (ha : 0 ≤ a) (hb : 0 ≤ b) :
    S a b 0 = b+a ∧ S a b 0 ≤ P a b 0 := by
  have hs : S a b 0 = b+a := by
    simp [S,min_eq_right ha,max_eq_left ha,rankOmega_outer_zero ha]
  exact ⟨hs,by rw [hs,P,add_zero,add_comm]; exact (pair_le_omega ha hb).1⟩

def ActiveBound (a b t : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ s : ℕ, Solves (active (dim b N) (dim t N) (dim a N))
    (first (dim b N) (dim t N) (dim a N)) s → (N:ℝ)^S a b t ≤ C*s

theorem active_bound (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 ≤ t) : ActiveBound a b t := by
  rcases ht.eq_or_lt with e|ht'
  · subst t
    refine ⟨6,by norm_num,?_⟩
    filter_upwards [chunk_spec ha,eventually_ge_atTop 1] with N hdim hn
    intro s h
    have hw := single_token_bound h (dim_pos _ _)
    have hm := dim_pos b N
    have hd : 4 ≤ dim a N := by omega
    have h₁ : dim b N ≤ s := by
      have hh := Nat.mul_le_mul_left (dim b N) (show 3 ≤ dim a N - 1 by omega)
      omega
    have h₂ : dim b N * dim a N ≤ 6*s := by rw [Nat.mul_sub] at hw; omega
    rw [(zero_tokens ha.le hb).1,Real.rpow_add (by positivity : (0:ℝ)<N)]
    exact (mul_le_mul (dim_ge b N) (dim_ge a N) (by positivity) (Nat.cast_nonneg _)).trans
      (by exact_mod_cast h₂)
  let k := min a t
  let l := max a t
  let w := (16:ℝ)^rectangularRankExponent (l/k)
  have hp : 0 < w := by unfold w; positivity
  refine ⟨w*44,by positivity,?_⟩
  filter_upwards [rank_quarters (lt_min ha ht') (min_le_max),eventually_ge_atTop 1]
    with N hq hn
  rw [min_comm a t,max_comm a t,← dim_min hn,← dim_max hn] at hq
  intro s h
  obtain ⟨h₁,h₂⟩ := finite_entry_bound (dim_pos b N) (by omega) (by omega) h
  have hr : (dim b N:ℝ) * asymptoticRank (min (dim t N) (dim a N)/4)
      (max (dim t N) (dim a N)/4) ≤ 44*s :=
    h₁.trans (by exact_mod_cast h₂)
  have hq' : (N:ℝ)^rankOmega k l k ≤ w * asymptoticRank (min (dim t N) (dim a N)/4)
      (max (dim t N) (dim a N)/4) := by
    simpa only [w,k,l,min_comm a t,max_comm a t] using hq.2
  rw [S,Real.rpow_add (by positivity : (0:ℝ)<N)]
  refine (mul_le_mul (dim_ge b N) hq' (by positivity) (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm,mul_assoc w]
  exact mul_le_mul_of_nonneg_left hr hp.le

theorem entry_lower (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop, (N:ℝ)^S a b t ≤ C*firstCost a b t N := by
  rcases ha.eq_or_lt with e|h
  · subst a
    obtain ⟨C,hC,h⟩ := finite_plain_power le_rfl hb ht
    refine ⟨C,hC,?_⟩
    filter_upwards [h] with N hN
    rw [(zero_outer hb ht).2,← (zero_outer hb ht).1]
    apply hN
    have h₁ (d : ℕ) [NeZero d] (e : d = 1) :
        Nonempty (RectDecomp d (dim b N*dim t N) d (6*treeCost (first (dim b N) (dim t N) d))) := by
      subst d
      exact single_feature_lower (optimal (dim b N) (dim t N) 1).2.1
    exact h₁ _ (dim_zero N)
  obtain ⟨C,hC,h'⟩ := active_bound h hb ht
  refine ⟨C,hC,?_⟩
  filter_upwards [h'] with N hN
  exact hN _ ((optimal _ _ _).2.1.restrict (subset_univ _))

/-- Theorem 3.1. Each cost has an eventual lower bound by a positive
constant times the exact power, and upper bounds at all positive slacks. -/
theorem sharp_growth (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    SharpGrowth (plainCost a b t) (P a b t) ∧
    SharpGrowth (firstCost a b t) (S a b t) ∧
    SharpGrowth (fullCost a b t) (max (P a b t) (S a b t)) ∧
    (0 < a → ActiveBound a b t) := by
  obtain ⟨hp,he,hf⟩ := upper_bounds ha hb ht
  obtain ⟨C,hC,h⟩ := finite_plain_power ha hb ht
  have hl := entry_lower ha hb ht
  refine ⟨⟨hp,C,hC,?_⟩,⟨he,hl⟩,⟨hf,?_⟩,fun h => active_bound h hb ht⟩
  · filter_upwards [h] with N hN
    exact hN _ (plain_lower isOpen_univ univ_nonempty (optimal _ _ _).1)
  · rcases le_total (P a b t) (S a b t) with hle|hle
    · rw [max_eq_right hle]
      obtain ⟨D,hD,hl⟩ := hl
      refine ⟨D,hD,?_⟩
      filter_upwards [hl] with N hN
      refine hN.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hD.le)
      exact treeCost_le (optimal _ _ _).2.2.first
    · rw [max_eq_left hle]
      refine ⟨C,hC,?_⟩
      filter_upwards [h] with N hN
      exact hN _ (full_lower (optimal _ _ _).2.2)

end MatrixComplexity.PerExampleGradientClipping
