import MatrixComplexityLean.ClippingExponents

/-!
# Uniform constants in the lower bounds

Cut down the outer axis before applying the rank inequality. This permits
a fixed scale factor, without changing the requested inner aspect even by
a vanishing amount.
-/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping

open CircuitWork DeltaRule AsymptoticCosts Filter Set

variable {a b t x y : ℝ} {m n L s N : ℕ}

def chunk (x : ℝ) (N : ℕ) := ⌊(N:ℝ)^x / 8⌋₊

theorem chunk_spec (hx : 0 < x) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ chunk x N ∧ chunk x N ≤ dim x N / 4 ∧
      (N:ℝ)^x ≤ 16*(chunk x N:ℝ) ∧ (chunk x N:ℝ) ≤ (N:ℝ)^x / 8 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^x) atTop atTop :=
    (tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 16] with N hn
  have hh : (chunk x N:ℝ) ≤ (N:ℝ)^x / 8 := Nat.floor_le (by positivity)
  have h₁ : 2 ≤ chunk x N := Nat.le_floor (by push_cast; linarith)
  have h₂ : 4 * chunk x N ≤ dim x N := by
    exact_mod_cast (show (4:ℝ)*(chunk x N:ℝ) ≤ dim x N by linarith [dim_ge x N])
  have h₃ : (N:ℝ)^x / 8 < (chunk x N:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨h₁,by omega,by linarith,hh⟩

theorem power_chunk (hx : 0 < x) (hy : 0 ≤ y) (hn : (N:ℝ)^x ≤ 16*(n:ℝ)) :
    (N:ℝ)^rankOmega x y x ≤
      (16:ℝ)^rectangularRankExponent (y/x) * (n:ℝ)^rectangularRankExponent (y/x) := by
  have hs : 0 ≤ rectangularRankExponent (y/x) :=
    le_trans (by norm_num) (two_le_rectangularRankExponent (div_nonneg hy hx.le))
  rw [rankOmega_equalOuter hx hy,Real.rpow_mul (Nat.cast_nonneg N),← Real.mul_rpow
    (by norm_num : (0:ℝ)≤16) (Nat.cast_nonneg n)]
  exact Real.rpow_le_rpow (by positivity) hn hs

theorem finite_plain_power (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop, ∀ s : ℕ, Nonempty (RectDecomp (dim a N)
      (dim b N * dim t N) (dim a N) (6*s)) → (N:ℝ)^P a b t ≤ C*s := by
  have hbt := add_nonneg hb ht
  have hm (n : ℕ) (hn : 1 ≤ n) : (n:ℝ)^(b+t) ≤ ((dim b n * dim t n : ℕ):ℝ) := by
    rw [Real.rpow_add (by positivity : 0 < (n:ℝ)),Nat.cast_mul]
    exact mul_le_mul (dim_ge b _) (dim_ge t _) (by positivity) (Nat.cast_nonneg _)
  rcases ha.eq_or_lt with e|h
  · subst a
    refine ⟨6,by norm_num,?_⟩
    filter_upwards [eventually_ge_atTop 1] with N hn
    rintro s ⟨D⟩
    rw [P,rankOmega_outer_zero hbt]
    have hc := (equalOuterPairSizes_le_rank (dim_pos _ _)
      (Nat.mul_pos (dim_pos _ _) (dim_pos _ _)) D).1
    rw [dim_zero,one_mul] at hc
    exact (hm N hn).trans (by exact_mod_cast hc)
  let w := rectangularRankExponent ((b+t)/a)
  refine ⟨16^w*6,by positivity,?_⟩
  filter_upwards [chunk_spec h,eventually_ge_atTop 1] with N hq hn
  rintro s ⟨D⟩
  obtain ⟨hq,hqa,h₁,h₂⟩ := hq
  have hr := div_nonneg hbt ha
  have he : (chunk a N:ℝ)^((b+t)/a) ≤ ((dim b N * dim t N:ℕ):ℝ) := by
    apply le_trans _ (hm N hn)
    have h' := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (chunk a N:ℝ))
      (show (chunk a N:ℝ) ≤ (N:ℝ)^a by linarith [Real.rpow_nonneg (Nat.cast_nonneg N) a]) hr
    rwa [← Real.rpow_mul (by positivity),mul_div_cancel₀ _ h.ne'] at h'
  have hle : chunk a N ≤ dim a N := by omega
  have hh := equalOuter_rank_bound hq hr he (restrictRectangularShape hle le_rfl hle D)
  refine (power_chunk h hbt h₁).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast hh

theorem asymptoticRank_restrict {n' : ℕ} (h : n ≤ n') (L : ℕ) :
    asymptoticRank n L ≤ asymptoticRank n' L := by
  apply le_csInf (roots_nonempty _ _)
  rintro _ ⟨k,r,⟨D⟩,rfl⟩
  have hn := Nat.pow_le_pow_left h (k+1)
  exact csInf_le (s := powerRoots n L)
    ⟨0,by rintro _ ⟨_,_,_,rfl⟩; positivity⟩
    ⟨k,r,⟨restrictRectangularShape hn le_rfl hn D⟩,rfl⟩

theorem rank_quarters (hx : 0 < x) (hy : x ≤ y) :
    ∀ᶠ N : ℕ in atTop, 4 ≤ dim x N ∧
      (N:ℝ)^rankOmega x y x ≤ (16:ℝ)^rectangularRankExponent (y/x) *
        asymptoticRank (dim x N/4) (dim y N/4) := by
  filter_upwards [chunk_spec hx,chunk_spec (hx.trans_le hy)] with N hx' hy'
  obtain ⟨hq,hqa,h₁,h₂⟩ := hx'
  have hh : (1:ℝ) ≤ y/x := (one_le_div hx).mpr hy
  have h₃ : (N:ℝ)^y / 8 ≤ ((dim y N / 4 : ℕ):ℝ) := by
    have hk : 4 ≤ dim y N / 2 := by omega
    have hw : dim y N ≤ 8*(dim y N / 4) := by omega
    have hh : (dim y N:ℝ) ≤ 8*((dim y N / 4 : ℕ):ℝ) := by exact_mod_cast hw
    linarith [dim_ge y N]
  have hr : (chunk x N:ℝ)^(y/x) ≤ ((dim y N / 4 : ℕ):ℝ) := by
    have h₄ := Real.rpow_le_rpow (by positivity) h₂ (zero_le_one.trans hh)
    rw [Real.div_rpow (by positivity) (by norm_num),← Real.rpow_mul (by positivity),
      mul_div_cancel₀ _ hx.ne'] at h₄
    apply h₄.trans
    apply le_trans _ h₃
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤8) hh)
  have ha := (aspect_le_asymptoticRank hq (zero_le_one.trans hh) hr).trans
    (asymptoticRank_restrict hqa _)
  exact ⟨by omega,(power_chunk hx (hx.le.trans hy) h₁).trans
    (mul_le_mul_of_nonneg_left ha (by positivity))⟩

end MatrixComplexity.PerExampleGradientClipping
