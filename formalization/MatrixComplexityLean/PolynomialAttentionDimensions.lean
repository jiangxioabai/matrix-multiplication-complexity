import MatrixComplexityLean.PolynomialAttentionEvaluation
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Simultaneous choices of the direct-sum dimensions

Choosing the inner dimension by a ceiling of a fixed power of the
outer dimension allows use of the rank inequality at a fixed aspect
ratio. A degree-dependent constant in the outer dimension pays for
the labels and both roundings.
-/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention

open CircuitWork AsymptoticCosts DeltaRule Filter

variable {a : ℝ} {k N m : ℕ}

def tau (k : ℕ) (a : ℝ) := min ((k:ℝ)*a) (1-a)
def aspect (k : ℕ) (a : ℝ) := (1-tau k a)/a

/-- k is the label size, equal to r minus two. -/
def lower (k : ℕ) (a : ℝ) := tau k a + a * rectangularRankExponent (aspect k a)

def blockSize (k : ℕ) (a : ℝ) (N : ℕ) := ⌊(1/((2:ℝ)*k+3))*(N:ℝ)^a⌋₊
def copies (k : ℕ) (a : ℝ) (m : ℕ) := ⌊(m:ℝ)^(tau k a / a)⌋₊
def labelWidth (k m : ℕ) := (2*k+1)*m

theorem tau_nonneg (k : ℕ) (ha : 0 < a) (ha' : a ≤ 1) : 0 ≤ tau k a :=
  le_min (by positivity) (by linarith)

theorem aspect_ge (k : ℕ) (ha : 0 < a) : 1 ≤ aspect k a := by
  rw [aspect, le_div_iff₀ ha]
  linarith [show tau k a ≤ 1-a from min_le_right _ _]

theorem block_growth (k : ℕ) (ha : 0 < a) :
    PowerGrowth (fun N => (blockSize k a N:ℝ)) a := by
  have h : PowerGrowth (fun N : ℕ => (N:ℝ)^a) a := by
    simpa only [one_mul] using PowerGrowth.nat.rpow a
  have hv := h.scale (show (0:ℝ)<1/(2*(k:ℝ)+3) by positivity)
  exact hv.floor ((hv.tendsto ha).eventually_ge_atTop _)

theorem copies_growth (k : ℕ) (ha : 0 < a) (ha' : a ≤ 1) :
    PowerGrowth (fun N => (copies k a (blockSize k a N):ℝ)) (tau k a) := by
  have hv := (block_growth k ha).rpow (tau k a/a)
  rw [mul_div_cancel₀ _ ha.ne'] at hv
  apply hv.floor
  filter_upwards [(block_growth k ha).tendsto ha |>.eventually_ge_atTop 1] with n hn
  exact Real.one_le_rpow hn (div_nonneg (tau_nonneg k ha ha') ha.le)

theorem block_fits (k : ℕ) (a : ℝ) (N : ℕ) :
    labelWidth k (blockSize k a N) + 2*blockSize k a N ≤ width a N := by
  have hc : (0:ℝ) < 2*k+3 := by positivity
  have he : (blockSize k a N:ℝ) ≤ (N:ℝ)^a / (2*k+3) := by
    rw [blockSize, show 1/(2*(k:ℝ)+3)*(N:ℝ)^a=(N:ℝ)^a/(2*k+3) by ring]
    exact Nat.floor_le (by positivity)
  have hb := (le_div_iff₀ hc).mp he
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (Nat.le_ceil _)
  unfold labelWidth
  push_cast
  nlinarith

theorem copies_fit_labels (k : ℕ) (ha : 0 < a) (hm : 1 ≤ m) :
    copies k a m ≤ (labelWidth k m).choose k := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have he : tau k a / a ≤ (k:ℝ) := (div_le_iff₀ ha).mpr (min_le_left _ _)
  have ht : copies k a m ≤ m^k := by
    apply Nat.cast_le (α := ℝ) |>.mp
    refine (Nat.floor_le (show 0 ≤ (m:ℝ)^(tau k a / a) by positivity)).trans ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hm' he
  apply ht.trans
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (Nat.pow_le_choose k (labelWidth k m))
  rw [le_div_iff₀ (by positivity)]
  have hd : m*k ≤ labelWidth k m+1-k := by
    unfold labelWidth
    have := Nat.mul_le_mul_left k hm
    apply Nat.le_sub_of_add_le
    nlinarith
  exact_mod_cast (Nat.mul_le_mul_left (m^k) (Nat.factorial_le_pow k)).trans
    (by rw [← mul_pow]; exact Nat.pow_le_pow_left hd k)

theorem copies_pos (k : ℕ) (ha : 0 < a) (ha' : a ≤ 1) (hm : 1 ≤ m) :
    1 ≤ copies k a m := by
  apply Nat.le_floor
  simpa using Real.one_le_rpow (show 1 ≤ (m:ℝ) by exact_mod_cast hm)
    (div_nonneg (tau_nonneg k ha ha') ha.le)

theorem block_inner (k : ℕ) (ha : 0 < a) (hm : 1 ≤ m) :
    m ≤ ⌈(m:ℝ)^(aspect k a)⌉₊ := by
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_trans _ (Nat.le_ceil _)
  exact Real.self_le_rpow_of_one_le (by exact_mod_cast hm) (aspect_ge k ha)

theorem block_scale (k : ℕ) (ha : 0 < a) (ha' : a ≤ 1) (hN : 1 ≤ N) :
    2*(blockSize k a N:ℝ)^(1/a) ≤ (N:ℝ) := by
  have hc : (0:ℝ) < 2*k+3 := by positivity
  have hb : (blockSize k a N:ℝ) ≤ ((N:ℝ)/2)^a := by
    have h : (blockSize k a N:ℝ) ≤ (N:ℝ)^a / (2*k+3) := by
      rw [blockSize, show 1/(2*(k:ℝ)+3)*(N:ℝ)^a=(N:ℝ)^a/(2*k+3) by ring]
      exact Nat.floor_le (by positivity)
    rw [Real.div_rpow (by positivity) (by norm_num)]
    refine h.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    have h₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha'
    rw [Real.rpow_one] at h₂
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht := Real.rpow_le_rpow (by positivity) hb (one_div_pos.mpr ha).le
  rw [← Real.rpow_mul (by positivity),mul_one_div_cancel ha.ne', Real.rpow_one] at ht
  linarith

theorem copies_fit_rows (k : ℕ) (ha : 0 < a) (ha' : a ≤ 1) (hN : 1 ≤ N)
    (hm : 1 ≤ blockSize k a N) :
    copies k a (blockSize k a N) * ⌈(blockSize k a N:ℝ)^(aspect k a)⌉₊ ≤ N := by
  let M := (blockSize k a N:ℝ)
  have h1 : 1 ≤ M := by unfold M; exact_mod_cast hm
  have hp := zero_lt_one.trans_le h1
  have he : (⌈M^(aspect k a)⌉₊:ℝ) ≤ 2*M^(aspect k a) := by
    have hu := Real.one_le_rpow h1 (zero_le_one.trans (aspect_ge k ha))
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hu)]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  refine (mul_le_mul (Nat.floor_le (show 0 ≤ M^(tau k a/a) by positivity)) he
    (by positivity) (by positivity)).trans ?_
  rw [mul_left_comm, ← Real.rpow_add hp, aspect, ← add_div, add_sub_cancel]
  exact block_scale k ha ha' hN

end MatrixComplexity.ExactPolynomialAttention
