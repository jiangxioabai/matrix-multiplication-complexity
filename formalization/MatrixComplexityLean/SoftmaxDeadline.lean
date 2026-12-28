import MatrixComplexityLean.SoftmaxSubquadratic

/-!
# An integer clock for every query

Stopping each call separately gives a deterministic bill for the whole
pass, including on inputs for which several calls use the same index.
Only a designated call needs a Markov bound. The exponent of the clock
is rational even for an irrational min-entropy promise.
-/

noncomputable section
namespace MatrixComplexity.SoftmaxSampling.OV

open Filter RationalSampling

structure Clock where
  num : ℕ
  den : ℕ
  pos : 0 < den
  factor : ℕ
  mul_pos : 0 < factor

def Clock.exponent (d : Clock) : ℝ := (d.num : ℝ) / d.den

def Clock.limit (d : Clock) (v : ℕ) : ℕ :=
  d.factor * 2 ^ roundedRatio (width v * d.num) d.den

theorem Clock.limit_pos (d : Clock) (v : ℕ) : 0 < d.limit v :=
  Nat.mul_pos d.mul_pos (pow_pos (by decide) _)

theorem Clock.limit_bounds (d : Clock) (v : ℕ) (hv : 0 < v) :
    d.factor * (v:ℝ)^d.exponent ≤ (d.limit v:ℝ) ∧
    (d.limit v:ℝ) ≤ (2 * d.factor * (2:ℝ)^d.exponent) * (v:ℝ)^d.exponent := by
  have he : 0 ≤ d.exponent := by unfold exponent; positivity
  let L := roundedRatio (width v * d.num) d.den
  have hb := roundedRatio_bounds (width v * d.num) d.den d.pos
  rw [Nat.cast_mul, mul_div_assoc] at hb
  have hL : (width v : ℝ) * d.exponent ≤ L ∧
      (L:ℝ) < (width v : ℝ) * d.exponent + 1 := hb
  have hw : (v:ℝ) ≤ (2:ℝ)^width v := by
    exact_mod_cast (show v ≤ 2 ^ width v from le_cover v)
  have hw' : (2:ℝ)^width v ≤ 2 * v := by
    exact_mod_cast (show 2 ^ width v ≤ 2 * v from (cover_lt_twice hv).le)
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hd : (d.limit v:ℝ) = (d.factor : ℝ) * (2:ℝ)^(L:ℝ) := by
    simp only [limit, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast, L]
  rw [hd]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hw he).trans (by
      rw [← Real.rpow_natCast_mul h2.le]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hL.1)
  · calc
      _ ≤ d.factor * (2:ℝ)^((width v:ℝ)*d.exponent+1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hL.2.le)
          (Nat.cast_nonneg _)
      _ = 2 * d.factor * ((2:ℝ)^width v)^d.exponent := by
        rw [Real.rpow_add h2, Real.rpow_natCast_mul h2.le, Real.rpow_one]
        ring
      _ ≤ 2 * d.factor * (2 * (v:ℝ))^d.exponent := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hw' he) (by positivity)
      _ = _ := by rw [Real.mul_rpow h2.le (Nat.cast_nonneg _)]; ring

def Bill.stop (T : Bill) (d : Clock) : Bill where
  build := T.build
  build_nn := T.build_nn
  online v := d.limit v
  online_nn _ := Nat.cast_nonneg _

theorem choose_clock (T : Bill) {a ε θ : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (he : 0 < ε) (ht : 0 < θ) (hT : Fast T (a - ε)) :
    ∃ d : Clock, (∀ᶠ v : ℕ in atTop, T.online v ≤ θ * d.limit v) ∧
      ∃ e : ℝ, 0 < e ∧ Fast (T.stop d) (a - e) := by
  let x := max 0 (a-ε)
  have hx : 0 ≤ x := le_max_left ..
  have hl : a - ε ≤ x := le_max_right ..
  have hu : x < a := max_lt ha (by linarith)
  obtain ⟨b,c,hbc,hb,hu'⟩ := rational_above hx (hu.trans_le ha') (sub_pos.mpr hu)
  obtain ⟨C,P,Q,hC,hP,hQ,hT⟩ := hT
  obtain ⟨M,hM⟩ := exists_nat_gt (Q/θ)
  have hM' : Q < θ * (M : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ ht).mp hM
  have hM0 : 0 < (M:ℝ) := (div_pos hQ ht).trans hM
  let d := Clock.mk b c (by omega) M (Nat.cast_pos.mp hM0)
  have hd : d.exponent < a := by change (b:ℝ)/c < a; linarith
  have hlo : a - ε ≤ d.exponent := hl.trans hb
  refine ⟨d, ?_, a-d.exponent, sub_pos.mpr hd, ?_⟩
  · filter_upwards [hT,eventually_ge_atTop 1] with v hv hv1
    calc
      _ ≤ Q * (v:ℝ)^(a-ε) := hv.2
      _ ≤ (θ * (M:ℝ)) * (v:ℝ)^d.exponent := mul_le_mul hM'.le
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hv1) hlo) (by positivity)
        (by positivity)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (d.limit_bounds v hv1).1 ht.le
  · rw [sub_sub_cancel]
    refine ⟨C,P,2 * d.factor * (2:ℝ)^d.exponent,hC,hP,?_,?_⟩
    · have := d.mul_pos
      positivity
    filter_upwards [hT,eventually_ge_atTop 1] with v hv hv1
    exact ⟨hv.1, (d.limit_bounds v hv1).2⟩

theorem eventually_tail {θ : ℝ} (ht : 0 < θ) {h : ℕ} (hh : 0 < h) :
    ∀ᶠ N : ℕ in atTop, (blockSize N h:ℝ) * (2:ℝ)^(-((2 * width N : ℕ):ℤ)) ≤ θ := by
  obtain ⟨offset, hoff⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (1/2 : ℝ) < 1)
  filter_upwards [eventually_width_ge offset] with N hN
  have hb := (bit_bounds N h hh).2
  have hbits : blockBits N h ≤ width N := by
    by_contra! h'
    have hmul := Nat.mul_le_mul_right h h'
    rw [Nat.succ_mul] at hmul
    have := Nat.le_mul_of_pos_right (width N) hh
    omega
  have h2 : (0 : ℝ) < 2 := by norm_num
  calc
    _ ≤ (2:ℝ)^(width N) * (2:ℝ)^(-((2 * width N : ℕ):ℤ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.pow_le_pow_right
        (by decide : 0 < 2) hbits)) (by positivity)
    _ = (1/2:ℝ)^width N := by
      rw [← zpow_natCast, ← zpow_add₀ h2.ne', show (width N:ℤ) + -((2 * width N : ℕ):ℤ) =
        -(width N:ℤ) by omega, zpow_neg, zpow_natCast, one_div_pow, one_div]
    _ ≤ _ := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hN).trans hoff.le

theorem eventually_cap {α : ℝ} (ha : α < 1) {h : ℕ} (hh : 0 < h) :
    ∀ᶠ N : ℕ in atTop, 8 ≤ ((4 * blockSize N h : ℕ):ℝ)^(1-α) := by
  have t : Tendsto (fun N => 4 * blockSize N h) atTop atTop :=
    tendsto_atTop_mono (fun N => by omega) (blocks_grow hh)
  exact ((tendsto_rpow_atTop (sub_pos.mpr ha)).comp
    (tendsto_natCast_atTop_atTop.comp t)).eventually_ge_atTop 8

end MatrixComplexity.SoftmaxSampling.OV
