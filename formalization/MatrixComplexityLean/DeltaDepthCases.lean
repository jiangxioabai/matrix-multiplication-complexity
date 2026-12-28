import MatrixComplexityLean.DeltaDepthTradeoff
import MatrixComplexityLean.PowerGrowth

/-!
# Depth cases at and below the power threshold

Round up the product of a power and a squared logarithm, then use the
larger of that width and the original number of channels. The logarithm
absorbs the depth constant even at the threshold.
-/
noncomputable section
namespace MatrixComplexity.DeltaRule
open Filter AsymptoticCosts
open scoped Topology

def depthWidth (θ : ℝ) (N : ℕ) := ⌈(N:ℝ) ^ (1-θ) * Real.log (N:ℝ) ^ 2⌉₊

theorem depthWidth_growth {θ : ℝ} (ht : θ < 1) :
    PowerGrowth (fun N => (depthWidth θ N : ℝ)) (1-θ) := by
  constructor
  · intro ε he
    refine ⟨2,by norm_num,?_⟩
    filter_upwards [eventually_log_pow_bound he zero_lt_one 2,
      eventually_ge_atTop (1:ℕ)] with n hl hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hpos := zero_lt_one.trans_le hn'
    have h := mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hpos.le (1-θ))
    rw [one_mul,← Real.rpow_add hpos] at h
    have h1 := Real.one_le_rpow hn' (by linarith : 0 ≤ 1 - θ + ε)
    unfold depthWidth
    linarith [Nat.ceil_lt_add_one (mul_nonneg (Real.rpow_nonneg hpos.le (1-θ))
      (sq_nonneg (Real.log (n:ℝ))))]
  · intro ε he
    filter_upwards [eventually_log_ge 1,eventually_ge_atTop (1:ℕ)] with n hl hn
    have h1 : 1 ≤ Real.log (n:ℝ) ^ 2 := by nlinarith
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (sub_le_self (1-θ) he.le)).trans ((le_mul_of_one_le_right
        (Real.rpow_nonneg (Nat.cast_nonneg n) _) h1).trans (Nat.le_ceil _))

theorem depthWidth_le {θ : ℝ} (ht : 0 < θ) : ∀ᶠ n in atTop, depthWidth θ n ≤ n := by
  filter_upwards [eventually_log_pow_bound ht zero_lt_one 2,
    eventually_ge_atTop (1:ℕ)] with n hl hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_left hl (Real.rpow_nonneg hp.le (1-θ))
  rw [one_mul,← Real.rpow_add hp,sub_add_cancel,Real.rpow_one] at h
  exact Nat.ceil_le.mpr h

theorem depthWidth_bound {θ D : ℝ} (ht : 0 < θ) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, depthWidth θ n ≤ r →
      D * (Real.log (n:ℝ) ^ 2 + ((n:ℝ) / r) * Real.log (n:ℝ)) ≤ (n:ℝ) ^ θ := by
  filter_upwards [eventually_log_ge (2*D),
    eventually_log_pow_bound ht (by positivity : 0 < 1/(2*D)) 2,
    eventually_ge_atTop (1:ℕ)] with n hL hbase hn
  intro r hr
  let x := (n:ℝ)
  let L := Real.log x
  have hx : 0 < x := by unfold x; exact_mod_cast hn
  have hl : 0 < L := (by positivity : 0 < 2*D).trans_le hL
  have hm : x ^ (1-θ) * L^2 ≤ (r:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hr)
  have hr' : 0 < (r:ℝ) := (by positivity : 0 < x ^ (1-θ) * L^2).trans_le hm
  have h1 : D * L^2 ≤ x ^ θ / 2 := by
    calc
      _ ≤ D * (1/(2*D) * x ^ θ) := mul_le_mul_of_nonneg_left hbase hD.le
      _ = _ := by field_simp
  have h2 : D * (x / (r:ℝ) * L) ≤ x ^ θ / 2 := by
    rw [← mul_div_right_comm,← mul_div_assoc]
    apply (div_le_iff₀ hr').mpr
    calc
      _ ≤ (L/2) * (x*L) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = x * L^2 / 2 := by ring
      _ = x^θ / 2 * (x^(1-θ) * L^2) := by
        have h : x^θ * x^(1-θ) = x := by rw [← Real.rpow_add hx,add_sub_cancel,Real.rpow_one]
        calc
          _ = (x^θ * x^(1-θ)) * L^2 / 2 := by rw [h]
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  rw [mul_add]
  exact (add_le_add h1 h2).trans_eq (add_halves _)

/-- Corollary 3.2(a,c) in one formula. At θ = 1-b the maximum
selects b. Below it, the first term of the work exponent becomes θ. -/
theorem delta_power_depth (m : ℕ → ℕ) {b θ : ℝ} (hb : 0 < b) (hb₁ : b < 1)
    (hθ : 0 < θ) (ht : θ < 1) (hbudget : ∀ᶠ n : ℕ in atTop, m n ≤ n)
    (hm : PowerGrowth (fun n => (m n:ℝ)) b) :
    ∃ error : ℕ → ℝ, Tendsto error atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∃ C : ArithmeticDeltaCircuit n n (m n),
        C.Computes ∧ C.program.DivisionFree ∧ (C.program.depth:ℝ) ≤ (n:ℝ)^θ ∧
        (C.program.arithmeticCount:ℝ) = (n:ℝ) ^ (deltaExponent (max b (1-θ)) + error n) := by
  let r n := max (m n) (depthWidth θ n)
  have hg : PowerGrowth (fun n => (r n:ℝ)) (max b (1-θ)) := by
    simpa only [r,Nat.cast_max] using hm.max (depthWidth_growth ht)
  have hr : ∀ᶠ n : ℕ in atTop, r n ≤ n :=
    (hbudget.and (depthWidth_le hθ)).mono fun _ h => max_le h.1 h.2
  obtain ⟨D,hD,e,he,hc⟩ := divisionFree_delta_growth r
    (hb.trans_le (le_max_left b (1-θ))) (max_le hb₁.le (by linarith)) hr hg.lower hg.upper
  refine ⟨e,he,?_⟩
  filter_upwards [hc,depthWidth_bound hθ hD] with n h hd
  obtain ⟨C,ha,hf,hdepth,hw⟩ := h
  obtain ⟨Q,hq,hqf,hqd,hqw⟩ := restrict_delta_channels (le_max_left (m n) _) C ha hf
  exact ⟨Q,hq,hqf,hqd.symm ▸ hdepth.trans (hd _ (le_max_right _ _)),hqw.symm ▸ hw⟩

/-- Corollary 3.2(b) and the polylogarithmic-depth upper bound
in part (c), obtained with a single chunk. -/
theorem delta_log_squared_depth (m : ℕ → ℕ) (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N) :
    ∃ B > (0:ℝ), ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, ∃ C : ArithmeticDeltaCircuit N N (m N),
        C.Computes ∧ C.program.DivisionFree ∧
        (C.program.depth : ℝ) ≤ B * Real.log (N:ℝ)^2 ∧
        (C.program.arithmeticCount : ℝ) = (N:ℝ) ^ (sInf {τ | LongFirstRankBigO 1 τ} + e N) := by
  obtain ⟨D,hD,e,he,hc⟩ := divisionFree_delta_growth id zero_lt_one le_rfl
    (Eventually.of_forall fun _ => le_rfl) PowerGrowth.nat.lower PowerGrowth.nat.upper
  refine ⟨2*D,by positivity,e,he,?_⟩
  filter_upwards [hc,hbudget,eventually_log_ge 1,eventually_ge_atTop (1:ℕ)] with n h hm hl hn
  obtain ⟨C,ha,hf,hd,hw⟩ := h
  obtain ⟨Q,hq,hqf,hqd,hqw⟩ := restrict_delta_channels hm C ha hf
  refine ⟨Q,hq,hqf,?_,?_⟩
  · rw [hqd]
    refine hd.trans ?_
    simp only [id,div_self (show (n:ℝ) ≠ 0 by positivity),one_mul]
    have hs : Real.log (n:ℝ) ≤ Real.log (n:ℝ)^2 := by nlinarith
    nlinarith
  · rw [hqw]
    simpa only [deltaExponent,sub_self,zero_add] using hw

end MatrixComplexity.DeltaRule
