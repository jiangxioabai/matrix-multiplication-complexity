import MatrixComplexityLean.SoftmaxBlockSizes

/-!
# Charging an entire blocked reduction

Preprocessing is paid once per block. Online time is charged in expectation
over both sources of coins. The estimate permits an arbitrary fixed
polylogarithmic simulation cost and a polynomial number of advice strings.
The saving is independent of the constant in the source dimension.
-/

noncomputable section
namespace MatrixComplexity.SoftmaxSampling.OV

open Filter RationalSampling

/-- A worst-case preprocessing bound and a worst-input expected query bound.
Both functions take vocabulary size as their argument. -/
structure Bill where
  build : ℕ → ℝ
  online : ℕ → ℝ
  build_nn : ∀ v, 0 ≤ build v
  online_nn : ∀ v, 0 ≤ online v

def Fast (T : Bill) (a : ℝ) : Prop :=
  ∃ (C p q : ℝ), 1 ≤ C ∧ 0 < p ∧ 0 < q ∧ ∀ᶠ v : ℕ in atTop,
    T.build v ≤ p * (v : ℝ)^C ∧ T.online v ≤ q * (v : ℝ)^a

/-- Table construction costs a linear number of row writes. Each query
includes preparation, rollback and verification of the reported row.
We count row work here and include polylogarithms separately. -/
def sweep (T : Bill) (N h v : ℕ) : ℝ :=
  let B : ℝ := blockCount N (blockSize N h)
  B * (T.build v + v) + B * N * (T.online v + 1)

def Saves (T : Bill) (h : ℕ) (v : ℕ → ℕ) (s : ℝ) : Prop :=
  0 < s ∧ s ≤ 1 / 4 ∧ ∀ k : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop,
    (N : ℝ)^(s/2) * ((1 + Real.log N)^k * sweep T N h (v N)) ≤
    D * (N : ℝ)^(2 - s/2)

theorem rate_pos {h : ℕ} (hh : 0 < h) : 0 < rate h := by unfold rate; positivity

theorem blocks_grow {h : ℕ} (hh : 0 < h) :
    Tendsto (fun N => blockSize N h) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  have t : Tendsto (fun N : ℕ => (N : ℝ)^rate h) atTop atTop :=
    (tendsto_rpow_atTop (rate_pos hh)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, t.eventually_ge_atTop (n : ℝ)] with N hN hN'
  exact_mod_cast hN'.trans (block_size_bounds hN hh).1

theorem sweep_nonneg (T : Bill) (N h v : ℕ) : 0 ≤ sweep T N h v := by
  have := T.build_nn v
  have := T.online_nn v
  unfold sweep
  dsimp only
  positivity

theorem exponent_shrink {T : Bill} {a a' : ℝ} (h : Fast T a) (ha : a ≤ a') :
    Fast T a' := by
  obtain ⟨C,p,q,hC,hp,hq,h⟩ := h
  refine ⟨C,p,q,hC,hp,hq,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n hn hn1
  exact ⟨hn.1, hn.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) ha) hq.le)⟩

theorem absorb_growth {x m a K p u D : ℝ} (hx : 1 ≤ x) (hm : 0 ≤ m)
    (ha : 0 ≤ a) (hK : 0 < K) (hD : 0 < D) (hg : x ≤ K * m ^ p)
    (hu : u ≤ D * x^a) {w : ℝ} (hw : w ≤ x^a) :
    u + w ≤ ((D+1) * K ^ a) * m ^ (p * a) := by
  calc
    _ ≤ (D + 1) * x ^ a := by linarith
    _ ≤ (D + 1) * (K * m ^ p) ^ a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hg ha) (by positivity)
    _ = _ := by rw [Real.mul_rpow hK.le (Real.rpow_nonneg hm _), Real.rpow_mul hm, mul_assoc]

theorem choose_rate {C : ℝ} (hC : 0 < C) :
    ∃ h : ℕ, 0 < h ∧ rate h * C ≤ 1 / 2 := by
  obtain ⟨h,hh⟩ := exists_nat_gt (2*C)
  have hpos : 0 < (h : ℝ) := by linarith
  refine ⟨h, Nat.cast_pos.mp hpos, ?_⟩
  rw [rate, inv_mul_le_iff₀ hpos]
  linarith

theorem grow_sweep (T : Bill) (v : ℕ → ℕ → ℕ) {a K p : ℝ}
    (hT : Fast T a) (ha : 0 ≤ a) (hK : 0 < K) (hp : 0 < p) (hpa : p * a < 1)
    (hv : ∀ h N, blockSize N h ≤ v h N ∧ (v h N : ℝ) ≤ K * (blockSize N h : ℝ)^p) :
    ∃ h : ℕ, 0 < h ∧ ∃ s : ℝ, Saves T h (v h) s := by
  obtain ⟨C,P,Q,hC,hP,hQ,hT⟩ := hT
  have hC' : 0 < C := by linarith
  obtain ⟨h,hh,hγC⟩ := choose_rate (mul_pos hp hC')
  let ρ := 1 - p * a
  have hρ : 0 < ρ := sub_pos.mpr hpa
  have hρ' : ρ ≤ 1 := sub_le_self _ (mul_nonneg hp.le ha)
  let s := reductionSaving (rate h) ρ
  have hs : 0 < s := reductionSaving_pos (rate_pos hh) hρ
  have hs' : s ≤ 1/4 := by
    unfold s reductionSaving
    linarith [min_le_left (1/2 : ℝ) (rate h * ρ)]
  refine ⟨h, hh, s, hs, hs', ?_⟩
  intro k
  let A := (P+1) * K ^ C
  let B := (Q+1) * K ^ a
  let D := 2 * A * (2:ℝ)^(p*C) + 2 * B * (2:ℝ)^(1-ρ)
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨2^k * D, by positivity, ?_⟩
  have tv : Tendsto (v h) atTop atTop :=
    tendsto_atTop_mono (fun N => (hv h N).1) (blocks_grow hh)
  have tlog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (polylog_absorbed hs k)
  filter_upwards [tv.eventually hT, tlog, eventually_gt_atTop 0] with N ht hl hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hN)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hv1 : (1 : ℝ) ≤ v h N := by
    exact_mod_cast (show 1 ≤ v h N from (blockSize_pos N h).trans_le (hv h N).1)
  have hp' : T.build (v h N) + v h N ≤ A * (blockSize N h : ℝ)^(p*C) :=
    absorb_growth hv1 (Nat.cast_nonneg _) hC'.le hK hP (hv h N).2 ht.1
      (Real.self_le_rpow_of_one_le hv1 hC)
  have hq' : T.online (v h N) + 1 ≤ B * (blockSize N h : ℝ)^(1-ρ) := by
    rw [show 1-ρ = p*a by dsimp [ρ]; ring]
    exact absorb_growth hv1 (Nat.cast_nonneg _) ha hK hQ (hv h N).2 ht.2
      (Real.one_le_rpow hv1 ha)
  have hcost : sweep T N h (v h N) * (N:ℝ)^s ≤ D * (N:ℝ)^(2-s) := by
    refine le_trans ?_ (blocked_charge_subquadratic hN1 (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (rate_pos hh) hρ (mul_pos hp hC').le hγC hρ' hA.le hB.le
      (block_count_bound hN hh) (block_size_bounds hN hh).2)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left hp' (by positivity))
      (mul_le_mul_of_nonneg_left hq' (by positivity))
  calc
    _ ≤ (N : ℝ)^(s/2) * ((2^k * (N:ℝ)^s) * sweep T N h (v h N)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (sweep_nonneg ..)) (by positivity)
    _ = (2^k * (N:ℝ)^(s/2)) * (sweep T N h (v h N) * (N:ℝ)^s) := by ring
    _ ≤ (2^k * (N:ℝ)^(s/2)) * (D * (N:ℝ)^(2-s)) :=
      mul_le_mul_of_nonneg_left hcost (by positivity)
    _ = _ := by
      rw [show 2-s/2 = s/2 + (2-s) by ring, Real.rpow_add hN0]
      ring

/-- A sampler improvement gives a single integer blocking and replication
schedule. Neither parameter depends on the OV dimension multiplier. -/
theorem tagged_saving (T : Bill) {α ε : ℝ} (hα : 0 < α) (hα' : α < 1)
    (he : 0 < ε) (hT : Fast T (1 - α - ε)) :
    ∃ h b c : ℕ, 0 < h ∧ b < c ∧ α ≤ (b : ℝ)/c ∧
      ∃ s : ℝ, Saves T h (fun N => taggedSize N h b c) s := by
  let e := min ε ((1-α)/2)
  have he' : 0 < e := lt_min he (by linarith)
  have he1 : e ≤ (1-α)/2 := min_le_right ..
  have he2 : e ≤ ε := min_le_left ..
  obtain ⟨b,c,hbc,hl,hu⟩ := rational_above hα.le hα' he'
  have hβ : (b : ℝ)/c < 1 := by linarith
  have hβ' : 0 < 1 - (b : ℝ)/c := by linarith
  let p := 1 / (1 - (b : ℝ)/c)
  have hp : 0 < p := by unfold p; positivity
  have hpa : p * (1 - α - e) < 1 := by
    rw [show p = (1 - (b : ℝ)/c)⁻¹ from one_div _, inv_mul_lt_iff₀ hβ']
    linarith
  have hv : ∀ h N, blockSize N h ≤ taggedSize N h b c ∧
        (taggedSize N h b c : ℝ) ≤ 2 * (2:ℝ)^p * (blockSize N h : ℝ)^p := by
    intro h N
    refine ⟨?_, (tagged_size_bounds N h b c hbc hl).2⟩
    unfold taggedSize
    have hr : 0 < replication N h b c := by unfold replication; positivity
    exact le_trans (by omega : blockSize N h ≤ 2 * blockSize N h) (Nat.le_mul_of_pos_right _ hr)
  obtain ⟨h,hh,hs⟩ := grow_sweep T (fun h N => taggedSize N h b c)
    (exponent_shrink hT (show 1-α-ε ≤ 1-α-e by linarith)) (by linarith)
    (by positivity) hp hpa hv
  exact ⟨h,b,c,hh,hbc,hl,hs⟩

theorem greedy_saving (T : Bill) {ε : ℝ} (he : 0 < ε) (hT : Fast T (1 - ε)) :
    ∃ h : ℕ, 0 < h ∧ ∃ s : ℝ, Saves T h (fun N => 4 * blockSize N h) s := by
  let e := min ε (1/2)
  have he' : 0 < e := lt_min he (by norm_num)
  have he1 : e ≤ 1/2 := min_le_right ..
  have he2 : e ≤ ε := min_le_left ..
  apply grow_sweep T (fun h N => 4 * blockSize N h) (exponent_shrink hT
    (show 1-ε ≤ 1-e by linarith)) (by linarith)
    (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1) (by linarith)
  intro h N
  constructor
  · omega
  · simp

end MatrixComplexity.SoftmaxSampling.OV
