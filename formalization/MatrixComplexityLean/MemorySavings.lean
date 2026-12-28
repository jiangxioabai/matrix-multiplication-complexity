import MatrixComplexityLean.MemoryTradeoff

/-! # Budgets with a subpolynomial loss of available measurements -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open CircuitWork AsymptoticCosts DeltaRule Functional Filter
open scoped Topology
variable {a b x y : ℝ} {M : ℕ → ℕ}

theorem quadratic_space {n : ℕ} (hn : 2 ≤ n) :
    (n:ℝ)^2 ≤ 2*((n*(n-1):ℕ):ℝ) ∧ ((n*(n-1):ℕ):ℝ) ≤ (n:ℝ)^2 := by
  have he : n*(n-1) + n = n*n := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  exact_mod_cast (show n^2 ≤ 2*(n*(n-1)) ∧ n*(n-1) ≤ n^2 by constructor <;> nlinarith)

theorem room (ha : 0 < a) (hau : a ≤ 1)
    (hk : LowerBound (fun n => (deficit n (M n):ℝ)) 2) :
    PowerGrowth (cost a M) (rankOmega 1 a 1) := by
  have he : LowerBound (effective M) 1 := by
    intro ε hε
    filter_upwards [hk (2*ε) (by positivity)] with n hn
    apply le_of_sq_le_sq _ (zero_le_one.trans (effective_ge M n))
    rw [effective_sq,← Real.rpow_mul_natCast (by positivity)]
    push_cast
    rw [show (1-ε)*2 = 2-2*ε by ring]
    exact hn.trans (le_max_right _ _)
  have hn : (2:ℝ) ≤ rankOmega 1 a 1 := by
    simpa using (pair_le_omega zero_le_one ha.le).2
  have hu : PowerGrowth (cost a M) (tradeoff a 1) :=
    ⟨cost_upper ha hau zero_le_one (effective_upper M),cost_lower ha hau zero_le_one he⟩
  rwa [tradeoff,max_eq_right hn] at hu

theorem eventual_fraction {δ C : ℝ} (hd : 0 < δ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^(2-δ) ≤ (n:ℝ)^2 := by
  filter_upwards [((tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C,
    eventually_ge_atTop 1] with n hn hn'
  have hp : 0 < (n:ℝ) := by positivity
  rw [Real.rpow_sub hp,Real.rpow_two,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans_eq (mul_comm _ _)

theorem subquadratic (ha : 0 < a) (hau : a ≤ 1)
    {δ : ℝ} (hd : 0 < δ) (h : ∀ᶠ n in atTop, (M n:ℝ) ≤ (n:ℝ)^(2-δ)) :
    PowerGrowth (cost a M) (rankOmega 1 a 1) := by
  apply room ha hau
  apply lowerBound_of_scaled_bound (by norm_num : (0:ℝ)<4)
  filter_upwards [h,eventual_fraction hd (by norm_num : (0:ℝ)<4),eventually_ge_atTop 2]
    with n hn hn' hn''
  have he : ((n*(n-1):ℕ):ℝ) ≤ (deficit n (M n):ℝ) + (M n:ℝ) := by
    unfold deficit
    exact_mod_cast (show n*(n-1) ≤ n*(n-1)-M n+M n by omega)
  rw [Real.rpow_two]
  linarith [(quadratic_space hn'').1]

theorem no_storage (ha : 0 < a) (hau : a ≤ 1) :
    PowerGrowth (cost a (fun _ => 0)) (rankOmega 1 a 1) :=
  subquadratic ha hau zero_lt_one (Eventually.of_forall (by intro n; simp; positivity))

def logBudget (n : ℕ) := n*(n-1) - ⌊(n:ℝ)^2 / Real.log (n:ℝ)⌋₊

theorem log_growth : PowerGrowth (fun n : ℕ => Real.log (n:ℝ)) 0 := by
  constructor
  · intro ε hε
    refine ⟨1,zero_lt_one,?_⟩
    simpa using eventually_log_pow_bound hε zero_lt_one 1
  · apply lowerBound_of_scaled_bound zero_lt_one
    simpa using eventually_log_ge 1

theorem log_budget (ha : 0 < a) (hau : a ≤ 1) :
    PowerGrowth (cost a logBudget) (rankOmega 1 a 1) := by
  apply room ha hau
  have h := square_growth.div log_growth
  rw [sub_zero] at h
  have hg := h.floor ((h.tendsto (by norm_num)).eventually_ge_atTop 1)
  intro ε hε
  filter_upwards [hg.lower _ hε,eventually_log_ge 2,eventually_ge_atTop 2] with n hn hl hn'
  have he : ⌊(n:ℝ)^2 / Real.log (n:ℝ)⌋₊ ≤ n*(n-1) := by
    apply Nat.floor_le_of_le
    apply (div_le_iff₀ (by linarith : 0 < Real.log (n:ℝ))).mpr
    nlinarith [(quadratic_space hn').1, Nat.cast_nonneg (α := ℝ) (n*(n-1))]
  rw [deficit,logBudget,Nat.sub_sub_self he]
  exact hn

def translates (δ : ℝ) := ⌊2/δ⌋₊ + 1

theorem eventual_translates {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^2 * (2/(n:ℝ)^δ)^translates δ < 1 := by
  let j := translates δ
  have ht : 2/δ < (j:ℝ) := by simpa [j,translates] using Nat.lt_floor_add_one (2/δ)
  have hp := sub_pos.mpr ((div_lt_iff₀ hd).mp ht)
  filter_upwards [((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop ((2:ℝ)^j)),eventually_ge_atTop 1] with n hn hn'
  have hh : 0 < (n:ℝ) := by positivity
  change (2:ℝ)^j < (n:ℝ)^((j:ℝ)*δ-2) at hn
  rw [Real.rpow_sub hh,mul_comm (j:ℝ) δ,Real.rpow_mul_natCast hh.le,Real.rpow_two,lt_div_iff₀ (by positivity)] at hn
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,mul_comm]
  exact hn

/-- Corollary 4.2, with the index independent of both d and M. -/
theorem finite_subquadratic {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ d M : ℕ, 1 ≤ d → (M:ℝ) ≤ (N:ℝ)^(2-δ) →
      rectRank N d (N-1) ≤ (2*translates δ)*Cback N d M := by
  filter_upwards [eventual_translates hd,eventually_ge_atTop 2] with N hn hn'
  intro d M hd' hM
  have hN : 1 ≤ N := by omega
  have hpos : 0 < (N:ℝ) := by positivity
  letI : NeZero (N-1) := ⟨by omega⟩
  letI : NeZero (N-1+1) := ⟨by omega⟩
  obtain ⟨W,hW,⟨D⟩⟩ := work_projection hN hd' M
  have hh : (Module.finrank ℝ W:ℝ) ≤ ((N*(N-1):ℕ):ℝ) := by
    exact_mod_cast (show Module.finrank ℝ W ≤ N*(N-1) by
      simpa [Output,Row,Nat.sub_add_cancel hN] using W.finrank_le)
  have hh' : ((N*(N-1):ℕ):ℝ) ≤ (Module.finrank ℝ W:ℝ) + M := by
    unfold deficit at hW
    exact_mod_cast (show N*(N-1) ≤ Module.finrank ℝ W + M by omega)
  have h0 : 0 < ((N*(N-1):ℕ):ℝ) := by
    have := (quadratic_space hn').1
    nlinarith
  have hratio : 1 - (Module.finrank ℝ W:ℝ)/((N*(N-1):ℕ):ℝ) ≤ 2/(N:ℝ)^δ := by
    rw [show 1 - (Module.finrank ℝ W:ℝ)/((N*(N-1):ℕ):ℝ) =
        (((N*(N-1):ℕ):ℝ) - Module.finrank ℝ W)/((N*(N-1):ℕ):ℝ) by field_simp,
        div_le_div_iff₀ h0 (by positivity)]
    rw [Real.rpow_sub hpos,Real.rpow_two,le_div_iff₀ (by positivity)] at hM
    exact (mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr hh') (by positivity)).trans
      (hM.trans (quadratic_space hn').1)
  have hj : ((N*(N-1):ℕ):ℝ) * (1 - (Module.finrank ℝ W:ℝ)/(N*(N-1):ℕ))^translates δ < 1 :=
    lt_of_le_of_lt (mul_le_mul (quadratic_space hn').2
      (pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one h0).mpr hh)) hratio _)
      (pow_nonneg (sub_nonneg.mpr ((div_le_one h0).mpr hh)) _) (by positivity)) hn
  have hu := dense_projection (n := N-1+1) (m := N-1) (j := translates δ) W D
    (by rw [show (N-1+1)*(N-1) = N*(N-1) by rw [Nat.sub_add_cancel hN]]; exact hj)
  rw [Nat.sub_add_cancel hN] at hu
  exact hu.trans_eq (by ring)

end MatrixComplexity.MemoryRecomputationAttention
