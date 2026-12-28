import MatrixComplexityLean.SoftmaxOrthogonalVectors
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Blocking and reduction costs for the softmax lower bounds

The last block is filled with copies of one of its own vectors. The
finite reduction runs every block against every query. Only the
designated call for one optimal pair is needed for correctness.
-/

noncomputable section

namespace MatrixComplexity.SoftmaxSampling.OV

open Filter
open scoped BigOperators

def blockCount (N m : ℕ) : ℕ := (N - 1) / m + 1

theorem blockCount_le (N m : ℕ) : blockCount N m ≤ N / m + 1 := by
  unfold blockCount
  exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le N 1)) 1

def blockLeader {N m : ℕ} (hN : 0 < N) (b : Fin (blockCount N m)) : Fin N :=
  ⟨b.val * m, by
    have hb : b.val ≤ (N - 1) / m := Nat.le_of_lt_succ b.isLt
    have h := (Nat.mul_le_mul_right m hb).trans (Nat.div_mul_le_self (N - 1) m)
    omega⟩

/-- Out-of-range positions in the last block copy its first row. -/
def blockEntry {N m : ℕ} (hN : 0 < N) (b : Fin (blockCount N m)) (i : Fin m) : Fin N :=
  if h : b.val * m + i.val < N then ⟨b.val * m + i.val, h⟩ else blockLeader hN b

theorem blockEntry_eq_of_lt {N m : ℕ} (hN : 0 < N) (b : Fin (blockCount N m)) (i : Fin m)
    (h : b.val * m + i.val < N) : (blockEntry hN b i).val = b.val * m + i.val := by
  simp [blockEntry, h]

theorem blockEntry_mem_block {N m : ℕ} (hN : 0 < N) (b : Fin (blockCount N m)) (i : Fin m) :
    b.val * m ≤ (blockEntry hN b i).val ∧ (blockEntry hN b i).val < (b.val + 1) * m := by
  unfold blockEntry
  split
  · have hi := i.isLt
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  · have hm := i.isLt
    simp only [blockLeader, Nat.add_mul, Nat.one_mul]
    omega

theorem blockEntry_covers {N m : ℕ} (hN : 0 < N) (hm : 0 < m) (i : Fin N) :
    ∃ b : Fin (blockCount N m), ∃ j : Fin m, blockEntry hN b j = i := by
  have hi : i.val ≤ N - 1 := by have hh := i.isLt; omega
  let b : Fin (blockCount N m) :=
    ⟨i.val / m, Nat.lt_succ_of_le (Nat.div_le_div_right hi)⟩
  let j : Fin m := ⟨i.val % m, Nat.mod_lt _ hm⟩
  have hsplit : b.val * m + j.val = i.val := by
    change i.val / m * m + i.val % m = i.val
    calc
      _ = i.val % m + m * (i.val / m) := by ac_rfl
      _ = _ := Nat.mod_add_div _ _
  have ht : b.val * m + j.val < N := by rw [hsplit]; exact i.isLt
  refine ⟨b, j, Fin.ext ?_⟩
  rw [blockEntry_eq_of_lt hN b j ht, hsplit]

theorem block_query_no_overestimate {N m : ℕ} (hN : 0 < N)
    (score : Fin N → Fin N → ℤ) (best : ℤ) (hbest : ∀ x y, score x y ≤ best)
    (b : Fin (blockCount N m)) (y : Fin N) (selected : Fin m) :
    score (blockEntry hN b selected) y ≤ best :=
  hbest _ _

theorem block_designated_query {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (score : Fin N → Fin N → ℤ) (xbest ybest : Fin N)
    (hbest : ∀ x y, score x y ≤ score xbest ybest) :
    ∃ b : Fin (blockCount N m), ∃ j : Fin m,
      score (blockEntry hN b j) ybest = score xbest ybest ∧
      ∀ k : Fin m, score (blockEntry hN b k) ybest ≤ score (blockEntry hN b j) ybest := by
  obtain ⟨b, j, hj⟩ := blockEntry_covers hN hm xbest
  refine ⟨b, j, by rw [hj], ?_⟩
  intro k
  rw [hj]
  exact hbest _ _

section Charge

variable {N m blocks γ C ρ cPre cQuery : ℝ}

/-- Preprocessing is paid once per block, and online work is paid for
all block/query pairs. The middle two factors come from the rounding
of the block size upwards to a power of two. -/
theorem blocked_charge (hN : 1 ≤ N) (hm : 0 ≤ m) (hblocks : 0 ≤ blocks)
    (hγ : γ ≥ 0) (hC : 0 ≤ C) (hρ : ρ ≤ 1) (hp : 0 ≤ cPre) (hq : 0 ≤ cQuery)
    (hb : blocks ≤ 2 * N ^ (1 - γ)) (width : m ≤ 2 * N ^ γ) :
    blocks * (cPre * m ^ C) + blocks * N * (cQuery * m ^ (1 - ρ)) ≤
      (2 * cPre * (2 : ℝ) ^ C) * N ^ (1 + γ * (C - 1)) +
        (2 * cQuery * (2 : ℝ) ^ (1 - ρ)) * N ^ (2 - γ * ρ) := by
  have h0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hpow (s : ℝ) (hs : 0 ≤ s) : m ^ s ≤ (2 * N ^ γ) ^ s := Real.rpow_le_rpow hm width hs
  calc
    _ ≤ (2 * N ^ (1 - γ)) * (cPre * (2 * N ^ γ) ^ C) +
        (2 * N ^ (1 - γ)) * N * (cQuery * (2 * N ^ γ) ^ (1 - ρ)) := by
      apply add_le_add
      · exact mul_le_mul hb (mul_le_mul_of_nonneg_left (hpow C hC) hp) (by positivity) (by positivity)
      · exact mul_le_mul (mul_le_mul_of_nonneg_right hb h0.le)
          (mul_le_mul_of_nonneg_left (hpow (1 - ρ) (sub_nonneg.mpr hρ)) hq) (by positivity) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg h0.le _),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg h0.le _)]
      rw [← Real.rpow_mul h0.le, ← Real.rpow_mul h0.le]
      have he1 : (1 - γ) + γ * C = 1 + γ * (C - 1) := by ring
      have he2 : (1 - γ) + 1 + γ * (1 - ρ) = 2 - γ * ρ := by ring
      rw [← he1, ← he2, Real.rpow_add h0, Real.rpow_add h0, Real.rpow_add h0, Real.rpow_one]
      ring

def reductionSaving (γ ρ : ℝ) : ℝ := min (1 / 2) (γ * ρ) / 2

theorem reductionSaving_pos {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) :
    0 < reductionSaving γ ρ := by
  unfold reductionSaving
  exact div_pos (lt_min (by norm_num) (mul_pos hγ hρ)) (by norm_num)

theorem blocked_exponents_le (hγ : 0 ≤ γ) (hC : γ * C ≤ 1 / 2) :
    1 + γ * (C - 1) ≤ 2 - 2 * reductionSaving γ ρ ∧
      2 - γ * ρ ≤ 2 - 2 * reductionSaving γ ρ := by
  unfold reductionSaving
  have ha := min_le_left (1 / 2 : ℝ) (γ * ρ)
  have hb := min_le_right (1 / 2 : ℝ) (γ * ρ)
  constructor <;> nlinarith

/-- Paying up to N raised to the saving for the arithmetic overhead
still leaves a strictly subquadratic exponent in the reduction. -/
theorem blocked_charge_subquadratic (hN : 1 ≤ N) (hm : 0 ≤ m) (hblocks : 0 ≤ blocks)
    (hγ : 0 < γ) (hρ : 0 < ρ) (hC : 0 ≤ C) (hCγ : γ * C ≤ 1 / 2) (hρ' : ρ ≤ 1)
    (hp : 0 ≤ cPre) (hq : 0 ≤ cQuery) (hb : blocks ≤ 2 * N ^ (1 - γ)) (width : m ≤ 2 * N ^ γ) :
    (blocks * (cPre * m ^ C) + blocks * N * (cQuery * m ^ (1 - ρ))) * N ^ reductionSaving γ ρ ≤
      (2 * cPre * (2 : ℝ) ^ C + 2 * cQuery * (2 : ℝ) ^ (1 - ρ)) * N ^ (2 - reductionSaving γ ρ) := by
  let s := reductionSaving γ ρ
  let p := 2 * cPre * (2 : ℝ) ^ C
  let q := 2 * cQuery * (2 : ℝ) ^ (1 - ρ)
  have h0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hp' : 0 ≤ p := by dsimp [p]; positivity
  have hq' : 0 ≤ q := by dsimp [q]; positivity
  have he := blocked_exponents_le (ρ := ρ) hγ.le hCγ
  calc
    _ ≤ (p * N ^ (1 + γ * (C - 1)) + q * N ^ (2 - γ * ρ)) * N ^ s :=
      mul_le_mul_of_nonneg_right (blocked_charge hN hm hblocks hγ.le hC hρ' hp hq hb width)
        (Real.rpow_nonneg h0.le _)
    _ ≤ (p * N ^ (2 - 2 * s) + q * N ^ (2 - 2 * s)) * N ^ s :=
      mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN he.1) hp')
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN he.2) hq'))
        (Real.rpow_nonneg h0.le _)
    _ = _ := by
      change (p * N ^ (2 - 2 * s) + q * N ^ (2 - 2 * s)) * N ^ s = (p + q) * N ^ (2 - s)
      rw [← add_mul, mul_assoc, ← Real.rpow_add h0]
      congr 2 <;> ring

theorem polylog_absorbed {s : ℝ} (hs : 0 < s) (k : ℕ) :
    ∀ᶠ N : ℝ in atTop, (1 + Real.log N) ^ k ≤ (2 : ℝ) ^ k * N ^ s := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ), hsmall]
    with N hl hN hsmall
  have hlog : 0 ≤ Real.log N := by linarith
  have hpow : (Real.log N) ^ k ≤ N ^ s := by
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog _),
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hN) _), one_mul] using hsmall
  calc
    _ ≤ (2 * Real.log N) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = (2 : ℝ) ^ k * (Real.log N) ^ k := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

end Charge

section Stopping

variable {Ω : Type*} [Fintype Ω]

def costTail (cost : Ω → ℝ) (deadline : ℝ) : Finset Ω :=
  Finset.univ.filter fun ω => deadline < cost ω

theorem probability_past_deadline (p cost : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hc : ∀ ω, 0 ≤ cost ω)
    (deadline : ℝ) (hd : 0 < deadline) :
    (∑ ω ∈ costTail cost deadline, p ω) ≤ (∑ ω, p ω * cost ω) / deadline := by
  apply (le_div_iff₀ hd).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ ω ∈ costTail cost deadline, p ω * cost ω := by
      apply Finset.sum_le_sum
      intro ω hω
      have hh : deadline < cost ω := (Finset.mem_filter.mp hω).2
      exact mul_le_mul_of_nonneg_left hh.le (hp ω)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun ω _ _ => mul_nonneg (hp ω) (hc ω))

/-- If a designated query succeeds with mass 3θ and the deadline is
at least the expected-cost bound divided by θ, the completed success
mass is at least 2θ. -/
theorem completed_success (p cost : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hc : ∀ ω, 0 ≤ cost ω)
    (good : Finset Ω) (deadline θ : ℝ) (hd : 0 < deadline)
    (hgood : 3 * θ ≤ ∑ ω ∈ good, p ω)
    (hmean : (∑ ω, p ω * cost ω) ≤ θ * deadline) :
    2 * θ ≤ ∑ ω ∈ good.filter (fun ω => ¬deadline < cost ω), p ω := by
  have ht : (∑ ω ∈ costTail cost deadline, p ω) ≤ θ :=
    (probability_past_deadline p cost hp hc deadline hd).trans ((div_le_iff₀ hd).mpr hmean)
  have hsub : good.filter (fun ω => deadline < cost ω) ⊆ costTail cost deadline := by
    intro ω hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩
  have hremove : (∑ ω ∈ good.filter (fun ω => deadline < cost ω), p ω) ≤ θ :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hp ω)).trans ht
  have hsplit := Finset.sum_filter_add_sum_filter_not good (fun ω => deadline < cost ω) p
  linarith

theorem repeated_failure_lt_third (θ : ℝ) (hθ : 0 < θ) (hhalf : 2 * θ ≤ 1)
    (runs : ℕ) (hruns : 1 ≤ (runs : ℝ) * θ) :
    (1 - 2 * θ) ^ runs < 1 / 3 := by
  have h := Real.add_one_le_exp (-(2 * θ))
  have hstep : 1 - 2 * θ ≤ Real.exp (-(2 * θ)) := by linarith
  calc
    _ ≤ Real.exp (-(2 * θ)) ^ runs := pow_le_pow_left₀ (sub_nonneg.mpr hhalf) hstep _
    _ = Real.exp ((runs : ℝ) * (-(2 * θ))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by nlinarith)
    _ < _ := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 3)
      linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]

end Stopping

end MatrixComplexity.SoftmaxSampling.OV
