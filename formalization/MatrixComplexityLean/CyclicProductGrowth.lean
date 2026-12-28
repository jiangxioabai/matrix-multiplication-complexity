import MatrixComplexityLean.CircuitMatrixProducts

/-! # Common operation budget for the three rotated products -/

noncomputable section

namespace MatrixComplexity.CircuitWork

open DeltaRule DeltaRule.RectangularRankPowerProgram
open Filter AsymptoticCosts

variable {u v r : ℕ} {a b ε τ : ℝ}

theorem powerCost_upper (hu : 1 < u) (hr : 0 < r)
    (ht : 0 ≤ τ) (hRank : (r:ℝ) ≤ (u:ℝ)^τ) (he : 0 < ε) (v : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      (powerCost u v u r (Nat.log u n + 1) : ℝ) ≤ C * (n:ℝ)^(τ+ε) := by
  let S := u*v+v*u+u*u
  have hu' : 1 < (u:ℝ) := by exact_mod_cast hu
  have hlog := Real.log_pos hu'
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  refine ⟨(1+6*(S:ℝ)) * r,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_log_pow_bound he hlog 1] with n hn hl
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let k := Nat.log u n
  have hu0 := zero_lt_one.trans hu'
  have hp : (u:ℝ)^k ≤ n := by exact_mod_cast Nat.pow_log_le_self u (Nat.ne_of_gt hn)
  have hk : (k:ℝ) ≤ (n:ℝ)^ε := by
    apply le_of_mul_le_mul_right _ hlog
    rw [← Real.log_pow]
    rw [pow_one, mul_comm] at hl
    exact (Real.log_le_log (pow_pos hu0 _) hp).trans hl
  have h1 := Real.one_le_rpow hn' he.le
  have hs : 1+3*((k:ℝ)+1)*S ≤ (1+6*(S:ℝ))*(n:ℝ)^ε := by
    nlinarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) S),
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) S)]
  have hpp : (r:ℝ)^k ≤ (n:ℝ)^τ := by
    refine (pow_le_pow_left₀ hr'.le hRank k).trans ?_
    rw [Real.rpow_pow_comm hu0.le]
    exact Real.rpow_le_rpow (by positivity) hp ht
  change (((1+3*(k+1)*S)*r^(k+1) : ℕ) : ℝ) ≤ _
  push_cast
  rw [pow_succ, Real.rpow_add (zero_lt_one.trans_le hn')]
  exact (mul_le_mul hs (mul_le_mul_of_nonneg_right hpp hr'.le) (by positivity)
    (by positivity)).trans_eq (by ring)

theorem cyclicWork_upper (ha : 0 ≤ a) :
    Admissible (fun n => (cyclicWork n ⌈(n:ℝ)^a⌉₊ : ℝ)) (rectangularRankExponent a) := by
  intro ε he
  obtain ⟨u,r,hu,⟨D⟩,hr⟩ := exists_rectangularRankBase ha (half_pos he)
  let v := ⌈(u:ℝ)^a⌉₊
  have hu0 : 0 < u := by omega
  have hv : 0 < v := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hu0) _)
  obtain ⟨h1,h2⟩ := equalOuterPairSizes_le_rank hu0 hv D
  have hr0 := (Nat.mul_pos hu0 hv).trans_le h1
  have hs : 0 ≤ rectangularRankExponent a + ε/2 := by linarith [two_le_rectangularRankExponent ha]
  obtain ⟨C,hC,hc⟩ := powerCost_upper hu hr0 hs hr (half_pos he) v
  rw [show rectangularRankExponent a+ε/2+ε/2 = rectangularRankExponent a+ε by ring] at hc
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with n hn
  obtain ⟨hm,hp⟩ := powerShape hu ha (Nat.le_ceil ((u:ℝ)^a)) n
  exact (Nat.cast_le.mpr (cyclicWork_power D h1 h2 hm hp)).trans hn

/-- The width itself may carry a subpolynomial rounding factor. -/
theorem cyclicWork_variable {M : ℕ → ℕ} (hM : PowerGrowth (fun n => (M n:ℝ)) b)
    (hb : 0 < b) (ha : 0 ≤ a) :
    Admissible (fun n => (cyclicWork (M n) ⌈(M n:ℝ)^a⌉₊ : ℝ)) (b * rectangularRankExponent a) :=
  (cyclicWork_upper ha).reindex hM hb

end MatrixComplexity.CircuitWork
