import MatrixComplexityLean.AsymptoticGrowth

/-!
# Power growth with a vanishing exponent error

The two bounding inequalities are convenient for variable dimensions.
They are equivalent to the literal little-o formulation. No monotonicity
of the sequences is needed.
-/
namespace MatrixComplexity.AsymptoticCosts
open Filter
open scoped Topology

structure PowerGrowth (f : ℕ → ℝ) (b : ℝ) : Prop where
  upper : Admissible f b
  lower : LowerBound f b

variable {f g : ℕ → ℝ} {a b c : ℝ}

theorem PowerGrowth.iff_error :
    PowerGrowth f b ↔ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, f n = (n : ℝ) ^ (b + e n) := by
  refine ⟨fun h => exists_tendsto_zero_rpow_of_upper_lower h.upper h.lower,?_⟩
  rintro ⟨e,he,hf⟩
  constructor
  · intro ε hε
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [hf,he.eventually (gt_mem_nhds hε),eventually_ge_atTop (1:ℕ)]
      with n hn h h₁
    rw [hn,one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h₁)
      (add_le_add_right (le_of_lt h) _)
  · intro ε hε
    filter_upwards [hf,he.eventually (lt_mem_nhds (neg_lt_zero.mpr hε)),
      eventually_ge_atTop (1:ℕ)] with n hn h h₁
    rw [hn,sub_eq_add_neg]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h₁)
      (add_le_add_right (le_of_lt h) _)

theorem PowerGrowth.pos (h : PowerGrowth f b) : ∀ᶠ n in atTop, 0 < f n := by
  filter_upwards [h.lower 1 zero_lt_one,eventually_ge_atTop 1] with n hn h1
  exact (Real.rpow_pos_of_pos (show 0 < (n:ℝ) by exact_mod_cast h1) _).trans_le hn

theorem PowerGrowth.tendsto (h : PowerGrowth f b) (hb : 0 < b) : Tendsto f atTop atTop := by
  have hsmall : 0 < b - b/2 := by linarith
  exact tendsto_atTop_mono' atTop (h.lower _ (half_pos hb))
    ((tendsto_rpow_atTop hsmall).comp tendsto_natCast_atTop_atTop)

theorem PowerGrowth.mono (h : PowerGrowth f b) (h' : PowerGrowth g b)
    {w : ℕ → ℝ} (hl : ∀ᶠ n in atTop, f n ≤ w n) (hu : ∀ᶠ n in atTop, w n ≤ g n) :
    PowerGrowth w b := by
  constructor
  · intro ε hε
    obtain ⟨C,hC,hg⟩ := h'.upper ε hε
    exact ⟨C,hC,(hu.and hg).mono fun _ e => e.1.trans e.2⟩
  · intro ε hε
    exact ((h.lower ε hε).and hl).mono fun _ e => e.1.trans e.2

theorem PowerGrowth.max (hf : PowerGrowth f a) (hg : PowerGrowth g b) :
    PowerGrowth (fun n => max (f n) (g n)) (max a b) := by
  constructor
  · intro ε hε
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [eventually_le_rpow_of_admissible hf.upper hε,
      eventually_le_rpow_of_admissible hg.upper hε,eventually_ge_atTop (1:ℕ)] with n h h' hn
    rw [one_mul]
    have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact max_le (h.trans (Real.rpow_le_rpow_of_exponent_le h₁ (add_le_add_left (le_max_left _ _) _)))
      (h'.trans (Real.rpow_le_rpow_of_exponent_le h₁ (add_le_add_left (le_max_right _ _) _)))
  · intro ε hε
    filter_upwards [hf.lower ε hε,hg.lower ε hε] with n h h'
    rcases le_total a b with ha | hb
    · rw [max_eq_right ha]
      exact h'.trans (le_max_right _ _)
    · rw [max_eq_left hb]
      exact h.trans (le_max_left _ _)

theorem PowerGrowth.mul (hf : PowerGrowth f a) (hg : PowerGrowth g b) :
    PowerGrowth (fun n => f n * g n) (a+b) := by
  obtain ⟨e,he,h⟩ := iff_error.mp hf
  obtain ⟨d,hd,k⟩ := iff_error.mp hg
  refine iff_error.mpr ⟨fun n => e n + d n,by simpa using he.add hd,?_⟩
  filter_upwards [h,k,eventually_ge_atTop (1:ℕ)] with n hn kn h₁
  rw [hn,kn,← Real.rpow_add (by exact_mod_cast h₁ : (0:ℝ) < n)]
  congr 1
  ring

theorem PowerGrowth.nat : PowerGrowth (fun n => (n:ℝ)) 1 :=
  iff_error.mpr ⟨fun _ => 0,tendsto_const_nhds,Eventually.of_forall (by simp)⟩

theorem PowerGrowth.ceil_pow (ha : 0 ≤ a) :
    PowerGrowth (fun n => (⌈(n : ℝ)^a⌉₊ : ℝ)) a := by
  constructor
  · intro ε hε
    refine ⟨2,by norm_num,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h := Real.one_le_rpow hn' ha
    have h' := Real.rpow_le_rpow_of_exponent_le hn' (le_add_of_nonneg_right hε.le : a ≤ a + ε)
    linarith [(Nat.ceil_lt_add_one (zero_le_one.trans h))]
  · intro ε hε
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (sub_le_self _ hε.le)).trans
      (Nat.le_ceil _)

theorem eventually_log_pow_bound {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ^ k ≤ C * (n : ℝ) ^ δ := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hδ).bound hC
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall,
    eventually_ge_atTop (1:ℕ)] with n hn h₁
  have hlog := Real.log_nonneg (by exact_mod_cast h₁ : (1:ℝ) ≤ n)
  simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hn

theorem eventually_log_ge (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ Real.log (n:ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop x

end MatrixComplexity.AsymptoticCosts
