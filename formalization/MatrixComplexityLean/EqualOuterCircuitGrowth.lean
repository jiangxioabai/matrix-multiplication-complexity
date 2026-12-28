import MatrixComplexityLean.EqualOuterRankScaling
import MatrixComplexityLean.CyclicProductGrowth

/-!
# Rectangular products with equal outer dimensions

Allow variable inner sizes of the same growth, for example the product
of two independently rounded dimensions. The zero outer exponent uses
the inner-product rank directly.
-/

noncomputable section

namespace MatrixComplexity.AsymptoticCosts

open Filter

variable {a b : ℝ} {f g : ℕ → ℝ}

theorem Admissible.mul (hf : Admissible f a) (hg : Admissible g b)
    (hp : ∀ᶠ n in atTop, 0 ≤ g n) :
    Admissible (fun n => f n * g n) (a+b) := by
  intro ε he
  obtain ⟨u,hu,hu'⟩ := hf _ (half_pos he)
  obtain ⟨v,hv,hv'⟩ := hg _ (half_pos he)
  refine ⟨u*v,by positivity,?_⟩
  filter_upwards [hu',hv',hp,eventually_ge_atTop 1] with n h₁ h₂ h₃ hn
  refine (mul_le_mul h₁ h₂ h₃ (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.rpow_add (by positivity : 0 < (n:ℝ))]
  congr 2
  ring

/-- The lower inequality has no exponent slack. -/
structure SharpGrowth (f : ℕ → ℝ) (a : ℝ) : Prop where
  upper : Admissible f a
  omega : ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, (n:ℝ)^a ≤ C*f n

theorem SharpGrowth.power (h : SharpGrowth f a) : PowerGrowth f a := by
  obtain ⟨_,hc,hc'⟩ := h.omega
  exact ⟨h.upper,lowerBound_of_scaled_bound hc hc'⟩

end MatrixComplexity.AsymptoticCosts

namespace MatrixComplexity.DeltaRule

open CircuitWork AsymptoticCosts Filter

variable {x y : ℝ}

theorem outer_zero_lower (hy : 0 ≤ y) : ∀ t ∈ {t | WeightedRankBigO 0 y 0 t}, y ≤ t := by
    rintro t ⟨C,hC,h⟩
    apply le_of_lowerBound_of_admissible (PowerGrowth.ceil_pow hy).lower
    intro ε he
    refine ⟨C,hC,?_⟩
    filter_upwards [h,eventually_ge_atTop 1] with n hn h1
    rw [Real.rpow_zero,Nat.ceil_one] at hn
    obtain ⟨r,⟨D⟩,hr⟩ := hn
    have hpos : 0 < ⌈(n:ℝ)^y⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have hp := (equalOuterPairSizes_le_rank zero_lt_one hpos D).1
    rw [one_mul] at hp
    exact (Nat.cast_le.mpr hp).trans (hr.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1)
        (le_add_of_nonneg_right he.le)) hC.le))

theorem rankOmega_outer_zero (hy : 0 ≤ y) : rankOmega 0 y 0 = y := by
  have hu : WeightedRankBigO 0 y 0 y := by
    refine ⟨2,by norm_num,?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.rpow_zero,Nat.ceil_one]
    refine ⟨_,⟨entrywiseRectangularCoefficients _ _ _⟩,?_⟩
    rw [one_mul,one_mul]
    have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.one_le_rpow hh hy,Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg n) y)]
  have hl := outer_zero_lower hy
  exact le_antisymm (csInf_le ⟨_,hl⟩ hu) (le_csInf ⟨_,hu⟩ hl)

theorem pair_le_omega (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x+y ≤ rankOmega x y x ∧ 2*x ≤ rankOmega x y x := by
  rcases hx.eq_or_lt with e|h
  · subst x
    simp [rankOmega_outer_zero hy,hy]
  rw [rankOmega_equalOuter h hy]
  have h₁ := mul_le_mul_of_nonneg_left (one_add_le_rectangularRankExponent (div_nonneg hy hx)) hx
  rw [mul_add,mul_one,mul_div_cancel₀ _ h.ne'] at h₁
  refine ⟨h₁,?_⟩
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (two_le_rectangularRankExponent (div_nonneg hy hx)) hx

end MatrixComplexity.DeltaRule

namespace MatrixComplexity.CircuitWork

open AsymptoticCosts DeltaRule Filter

variable {u v m p : ℕ} {x y : ℝ}

theorem cyclicWork_mono (hm : m ≤ u) (hp : p ≤ v) :
    cyclicWork m p ≤ cyclicWork u v := by
  obtain ⟨a,b,c⟩ := cyclicWork_spec u v
  exact csInf_le (OrderBot.bddBelow _)
    (show Cyclic m p (cyclicWork u v) from
      ⟨a.restrict hm hp hm,b.restrict hp hm hm,c.restrict hm hm hp⟩)

theorem cyclicWork_one (p : ℕ) : cyclicWork 1 p ≤ 2*p := by
  apply csInf_le (OrderBot.bddBelow _)
  exact (show Cyclic 1 p (2*p) from
    ⟨(naiveProvides 1 p 1).mono (by ring_nf; omega),
      (naiveProvides p 1 1).mono (by ring_nf; omega),
      (naiveProvides 1 1 p).mono (by ring_nf; omega)⟩)

theorem equal_outer_work {M P : ℕ → ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : PowerGrowth (fun n => (M n:ℝ)) x)
    (hp : PowerGrowth (fun n => (P n:ℝ)) y)
    (hm0 : x = 0 → ∀ᶠ n in atTop, M n = 1)
    (hp0 : y = 0 → ∀ᶠ n in atTop, P n = 1) :
    Admissible (fun n => (cyclicWork (M n) (P n):ℝ)) (rankOmega x y x) := by
  rcases hx.eq_or_lt with h|hx'
  · subst x
    rw [rankOmega_outer_zero hy]
    apply (hp.upper.scale (by norm_num : (0:ℝ)<2)).reduce
    filter_upwards [hm0 rfl] with n hn
    rw [hn]
    exact_mod_cast cyclicWork_one (P n)
  rw [rankOmega_equalOuter hx' hy]
  rcases hy.eq_or_lt with h|hy'
  · subst y
    apply (cyclicWork_variable hm hx' (div_nonneg le_rfl hx)).reduce
    filter_upwards [hp0 rfl] with n hn
    simp [hn]
  let Q (n : ℕ) := max (M n) ⌈(P n:ℝ)^(x/y)⌉₊
  have hr := hp.rpow (x/y)
  rw [mul_div_cancel₀ _ hy'.ne'] at hr
  have hq : PowerGrowth (fun n => (Q n:ℝ)) x := by
    simpa only [Q,Nat.cast_max,max_self] using
      hm.max (hr.ceil ((hr.tendsto hx').eventually_ge_atTop 1))
  apply (cyclicWork_variable hq hx' (div_nonneg hy hx)).reduce
  filter_upwards with n
  apply Nat.cast_le.mpr
  apply cyclicWork_mono (le_max_left _ _)
  have hl : (P n:ℝ)^(x/y) ≤ Q n := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have ht := Real.rpow_le_rpow (by positivity) hl (div_nonneg hy hx)
  rw [← Real.rpow_mul (by positivity),show x/y*(y/x)=1 by field_simp,Real.rpow_one] at ht
  exact Nat.cast_le (α := ℝ) |>.mp (ht.trans (Nat.le_ceil _))

end MatrixComplexity.CircuitWork
