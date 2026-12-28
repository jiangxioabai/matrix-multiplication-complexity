import MatrixComplexityLean.ClippingOverhead

/-! # The Arithmetic Complexity of Exact Per-Example Gradient Clipping -/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping

open CircuitWork AsymptoticCosts DeltaRule Filter Set

/-- The lower bound is valid for a budget only on actual paths whose
inputs have every squared gradient norm strictly greater than one. -/
theorem active_paths {a b t : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      ∀ T : ClippingDecisionTree (Input (dim b N) (dim t N) (dim a N)) Unit 0, ∀ s : ℕ,
      (∀ z ∈ active (dim b N) (dim t N) (dim a N),
        T.eval z Fin.elim0 = some (first (dim b N) (dim t N) (dim a N) z)) →
      (∀ z ∈ active (dim b N) (dim t N) (dim a N), T.pathCost z Fin.elim0 ≤ s) →
        (N:ℝ)^S a b t ≤ C*s := by
  obtain ⟨C,hC,h⟩ := active_bound ha hb ht
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with N hN
  exact fun T s he hw => hN s (Solves.of_path_cost T he hw)

theorem balanced_exponents :
    P 1 1 1 = rankOmega 1 2 1 ∧ S 1 1 1 = 1 + rankOmega 1 1 1 ∧
      P 1 1 1 ≤ S 1 1 1 := by
  have h := rectangularRankExponent_add_inner (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1)
  refine ⟨by norm_num [P],by simp [S],?_⟩
  simp only [P,S,min_self,max_self,rankOmega_unitOuter (by norm_num : (0:ℝ)≤1+1),
    rankOmega_unitOuter zero_le_one]
  linarith

/-- Corollary 1.2 and the balanced specialization of the single-entry bound. -/
theorem balanced :
    SharpGrowth (plainCost 1 1 1) (rankOmega 1 2 1) ∧
    SharpGrowth (fullCost 1 1 1) (1+rankOmega 1 1 1) ∧
    SharpGrowth (firstCost 1 1 1) (1+rankOmega 1 1 1) ∧
    (polynomialOverhead 1 1 1 ↔ rankOmega 1 2 1 < 1+rankOmega 1 1 1) := by
  obtain ⟨h₁,h₂,h₃⟩ := balanced_exponents
  rw [← h₁,← h₂]
  obtain ⟨hp,he,hf,_⟩ := sharp_growth zero_le_one zero_le_one zero_le_one
  rw [max_eq_right h₃] at hf
  exact ⟨hp,hf,he,(overhead zero_le_one zero_le_one zero_le_one).2⟩

/-- An O(N^(1+γ)) algorithm for just the marked entry would improve the
square matrix multiplication exponent to at most γ. -/
theorem balanced_implication {γ : ℝ} (h : ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop,
    ∃ s : ℕ, Solves univ (first (dim 1 N) (dim 1 N) (dim 1 N)) s ∧ (s:ℝ) ≤ C*(N:ℝ)^(1+γ)) :
    rankOmega 1 1 1 ≤ γ := by
  have hu : Admissible (firstCost 1 1 1) (1+γ) := by
    obtain ⟨C,hC,h'⟩ := h
    intro ε he
    refine ⟨C,hC,?_⟩
    filter_upwards [h',eventually_ge_atTop 1] with N hN hn
    obtain ⟨s,hs,hc⟩ := hN
    exact (Nat.cast_le.mpr (treeCost_le hs)).trans (hc.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
        (le_add_of_nonneg_right he.le)) hC.le))
  linarith [le_of_lowerBound_of_admissible balanced.2.2.1.power.lower hu]

theorem balanced_profile (H : Hypothesis21) :
    SharpGrowth (plainCost 1 1 1) (25/8) ∧ SharpGrowth (fullCost 1 1 1) (13/4) ∧
      PowerGrowth (ratioCost 1 1 1) (1/8) := by
  obtain ⟨p,q,r,_⟩ := sharp_growth zero_le_one zero_le_one zero_le_one
  obtain ⟨hp,hs⟩ := profile H zero_lt_one zero_le_one zero_lt_one
  norm_num at hp hs
  rw [hp] at p
  rw [max_eq_right balanced_exponents.2.2,hs] at r
  have h := r.power.div p.power
  norm_num at h
  exact ⟨p,r,h⟩

end MatrixComplexity.PerExampleGradientClipping
