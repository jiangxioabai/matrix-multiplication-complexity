import MatrixComplexityLean.MemoryThreshold

/-! # Memory versus recomputation with converging and oscillating budgets -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open CircuitWork AsymptoticCosts DeltaRule Functional Filter
open scoped Topology
variable {a b x y : ℝ} {M : ℕ → ℕ}

theorem cost_lower (ha : 0 < a) (hau : a ≤ 1)
    (hb : 0 ≤ b) (hk : LowerBound (effective M) b) :
    LowerBound (cost a M) (tradeoff a b) := by
  have hf := cost_floor a M
  unfold tradeoff
  rcases le_total (rankOmega b a b) 2 with h|h
  · rwa [max_eq_left h]
  rw [max_eq_right h]
  have hb' : 0 < b := lt_of_le_of_ne hb (by
    intro he
    subst b
    rw [rankOmega_outer_zero ha.le] at h
    linarith)
  intro ε hε
  obtain ⟨c,_,hc,hu⟩ := cost_threshold ha hb' M
    (sub_lt_self (rankOmega b a b) hε)
  have he := hk _ (sub_pos.mpr hc)
  rw [sub_sub_cancel] at he
  exact (hu.and he).mono (fun _ e => e.1 e.2)

theorem memory_growth (ha : 0 < a) (hau : a ≤ 1)
    (h : Tendsto (rate M) atTop (𝓝 b)) :
    PowerGrowth (cost a M) (tradeoff a b) := by
  have hg := (effective_growth M).mp h
  have hb := le_of_lowerBound_of_admissible (effective_lower M) hg.upper
  exact ⟨cost_upper ha hau hb hg.upper,cost_lower ha hau hb hg.lower⟩

/-- Theorem 2.2 with the logarithmic limit and b_N exactly as printed. -/
theorem memory_tradeoff (ha : 0 < a) (hau : a ≤ 1)
    (h : Tendsto (rate M) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => Real.log (Cback n (side a n) (M n)) / Real.log n)
      atTop (𝓝 (max 2 (rankOmega b a b))) := by
  have h' := memory_growth ha hau h
  exact tendsto_logRatio_of_upper_lower h'.upper h'.lower

theorem all_costs_upper (ha : 0 < a) (hau : a ≤ 1) (M : ℕ → ℕ) :
    Admissible (cost a M) (tradeoff a (logExponent (effective M))) :=
  cost_upper ha hau (effective_exp M).1
    ((effective_upper M).at_logExponent (Eventually.of_forall fun n =>
      zero_lt_one.trans_le (effective_ge M n)))

/-- The limsup formula is valid without a closed form for the multiplication
exponent or convergence of the budget sequence. -/
theorem memory_limsup (ha : 0 < a) (hau : a ≤ 1) (M : ℕ → ℕ) :
    logExponent (cost a M) = tradeoff a (limsup (rate M) atTop) := by
  rw [rate_eq]
  let b := logExponent (effective M)
  let z := logExponent (cost a M)
  have hu := all_costs_upper ha hau M
  have hs : ∀ᶠ n in atTop, 1 ≤ cost a M n := (cost_ge a M).mono fun _ h => h.1
  have hz : 2 ≤ z := (cost_floor a M).le_logExponent hu
  have hb : 0 ≤ b := (effective_exp M).1
  change z = max 2 (rankOmega b a b)
  refine le_antisymm (hu.logExponent_le hs) (max_le hz ?_)
  by_contra! hx
  have hb' : 0 < b := hb.lt_of_ne (by
    intro he
    rw [← he,rankOmega_outer_zero ha.le] at hx
    linarith)
  obtain ⟨x,hx,hx'⟩ := exists_between hx
  obtain ⟨c,_,hc,hw⟩ := cost_threshold ha hb' M hx'
  have h := hu.at_logExponent (hs.mono fun _ hn => zero_lt_one.trans_le hn)
  obtain ⟨y,hy,hy'⟩ := exists_between hx
  have hl : Admissible (effective M) c := by
    apply admissible_of_power_le
    filter_upwards [hw,eventually_power_le h hy,eventually_ge_atTop 2] with n hn hn' hn''
    by_contra! he
    exact (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hn'' : (1:ℝ) < n) hy').not_ge
      ((hn he.le).trans hn')
  exact hc.not_ge (hl.logExponent_le (Eventually.of_forall (effective_ge M)))

theorem floor_iff (ha : 0 < a) (hau : a ≤ 1) (M : ℕ → ℕ) :
    PowerGrowth (cost a M) 2 ↔ tradeoff a (limsup (rate M) atTop) = 2 := by
  rw [← memory_limsup ha hau M]
  constructor
  · intro h
    exact le_antisymm (h.upper.logExponent_le ((cost_ge a M).mono fun _ h => h.1))
      (h.lower.le_logExponent h.upper)
  · intro h
    have hu := (all_costs_upper ha hau M).at_logExponent
      ((cost_ge a M).mono fun _ h => zero_lt_one.trans_le h.1)
    rw [h] at hu
    exact ⟨hu,cost_floor a M⟩

end MatrixComplexity.MemoryRecomputationAttention
