import MatrixComplexityLean.SoftmaxOrthogonalVectors
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Exact integer parameters of tagged replication

The replication count is a power of two. For a rational entropy
parameter, its exponent is obtained with one natural-number division.
The rounded count satisfies the promise without exceeding the
exponent needed for the reduction.
-/

namespace MatrixComplexity.SoftmaxSampling.OV

def roundedRatio (numerator denominator : ℕ) : ℕ :=
  (numerator + denominator - 1) / denominator

theorem roundedRatio_bounds (n d : ℕ) (hd : 0 < d) :
    (n : ℝ) / d ≤ roundedRatio n d ∧ (roundedRatio n d : ℝ) < (n : ℝ) / d + 1 := by
  let q := roundedRatio n d
  have hrem := Nat.mod_lt (n + d - 1) hd
  have hsum : (n + d - 1) % d + q * d = n + d - 1 := by
    rw [Nat.mul_comm q d]
    exact Nat.mod_add_div _ _
  have hlo : n ≤ q * d := by omega
  have hhi : q * d < n + d := by omega
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · apply (div_le_iff₀ hd').mpr
    exact_mod_cast hlo
  · have h : (q : ℝ) < ((n : ℝ) + d) / d := (lt_div_iff₀ hd').mpr (by exact_mod_cast hhi)
    rwa [add_div, div_self hd'.ne'] at h

def rationalReplicationExponent (ell b c : ℕ) : ℕ := roundedRatio (ell * b) (c - b)

theorem rationalReplicationExponent_bounds (ell b c : ℕ) (hbc : b < c) :
    let β := (b : ℝ) / c
    let k := rationalReplicationExponent ell b c
    (ell : ℝ) * β / (1 - β) ≤ k ∧ (k : ℝ) < (ell : ℝ) * β / (1 - β) + 1 := by
  let β := (b : ℝ) / c
  have hc : 0 < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ : 0 < (c : ℝ) - b := sub_pos.mpr (by exact_mod_cast hbc)
  have heq : (ell : ℝ) * β / (1 - β) = ((ell * b : ℕ) : ℝ) / ((c - b : ℕ) : ℝ) := by
    rw [Nat.cast_sub hbc.le, Nat.cast_mul]
    unfold β
    have hb : 0 < 1 - (b : ℝ) / c := sub_pos.mpr ((div_lt_one hc).mpr (by exact_mod_cast hbc))
    field_simp [hc.ne', hδ.ne', hb.ne'] <;> ring
  change (ell : ℝ) * β / (1 - β) ≤ (rationalReplicationExponent ell b c : ℝ) ∧
    (rationalReplicationExponent ell b c : ℝ) < (ell : ℝ) * β / (1 - β) + 1
  rw [heq]
  exact roundedRatio_bounds (ell * b) (c - b) (by omega)

def replicatedVocabulary (ell k : ℕ) : ℕ := 2 ^ (ell + k)

theorem replicatedVocabulary_eq (ell k : ℕ) : replicatedVocabulary ell k = 2 ^ ell * 2 ^ k := by
  simp [replicatedVocabulary, pow_add]

theorem replication_size_bounds (ell k : ℕ) (β : ℝ) (hβ : β < 1)
    (lo : (ell : ℝ) * β / (1 - β) ≤ k) (hi : (k : ℝ) < (ell : ℝ) * β / (1 - β) + 1) :
    (replicatedVocabulary ell k : ℝ) ^ β ≤ (2 : ℝ) ^ k ∧
      (replicatedVocabulary ell k : ℝ) < 2 * ((2 : ℝ) ^ ell) ^ (1 / (1 - β)) := by
  have hβ' : 0 < 1 - β := sub_pos.mpr hβ
  have he : ((ell : ℝ) + k) * β ≤ k := by
    have h := (div_le_iff₀ hβ').mp lo
    nlinarith
  have heq : (ell : ℝ) + (ell : ℝ) * β / (1 - β) = (ell : ℝ) / (1 - β) := by
    field_simp [hβ'.ne'] <;> ring
  have he' : (ell : ℝ) + k < (ell : ℝ) * (1 / (1 - β)) + 1 := by
    rw [mul_one_div]
    linarith
  have hv : (replicatedVocabulary ell k : ℝ) = (2 : ℝ) ^ ((ell : ℝ) + k) := by
    rw [← Nat.cast_add, Real.rpow_natCast, replicatedVocabulary, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (0 : ℝ) < 2 := by norm_num
  constructor
  · rw [hv, ← Real.rpow_mul h2.le]
    calc
      _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he
      _ = _ := Real.rpow_natCast _ _
  · rw [hv]
    calc
      _ < (2 : ℝ) ^ (1 + (ell : ℝ) * (1 / (1 - β))) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = _ := by rw [Real.rpow_add h2, Real.rpow_one, Real.rpow_natCast_mul h2.le]

theorem replication_supports_alpha (ell k : ℕ) (α β : ℝ) (hαβ : α ≤ β)
    (hrep : (replicatedVocabulary ell k : ℝ) ^ β ≤ (2 : ℝ) ^ k) :
    (replicatedVocabulary ell k : ℝ) ^ α ≤ (2 : ℝ) ^ k := by
  have h1 : (1 : ℝ) ≤ replicatedVocabulary ell k := by
    have hh : 1 ≤ replicatedVocabulary ell k := Nat.succ_le_of_lt (by unfold replicatedVocabulary; positivity)
    exact_mod_cast hh
  exact (Real.rpow_le_rpow_of_exponent_le h1 hαβ).trans hrep

/-- The finite cap supplied to the sampler is in the required range
whenever the replicated atoms meet the entropy promise. -/
theorem rounded_cap_le (m r : ℕ) (α : ℝ) (hm : 0 < m) (hr : 0 < r)
    (hrep : ((2 * m * r : ℕ) : ℝ) ^ α ≤ r) :
    ⌈(8 / 5 : ℝ) * m⌉₊ ≤ ⌈((2 * m * r : ℕ) : ℝ) ^ (1 - α)⌉₊ := by
  let V : ℝ := (2 * m * r : ℕ)
  have hV : 0 < V := by unfold V; positivity
  have hα : 0 < V ^ α := Real.rpow_pos_of_pos hV _
  apply Nat.ceil_mono
  apply (mul_le_mul_iff_of_pos_right hα).mp
  have he : V ^ (1 - α) * V ^ α = V := by
    rw [← Real.rpow_add hV, sub_add_cancel, Real.rpow_one]
  change (8 / 5 : ℝ) * m * V ^ α ≤ V ^ (1 - α) * V ^ α
  rw [he]
  calc
    _ ≤ (8 / 5 : ℝ) * m * r := mul_le_mul_of_nonneg_left hrep (by positivity)
    _ ≤ V := by
      unfold V
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) r)]

noncomputable def onlineSaving (α β ε : ℝ) : ℝ := 1 - (1 - α - ε) / (1 - β)

theorem onlineSaving_pos (α β ε : ℝ) (hβ : β < 1) (hε : β < α + ε) :
    0 < onlineSaving α β ε := by
  unfold onlineSaving
  apply sub_pos.mpr
  apply (div_lt_one (sub_pos.mpr hβ)).mpr
  linarith

theorem onlineSaving_le_one (α β ε : ℝ) (hβ : β < 1) (hε : α + ε ≤ 1) :
    onlineSaving α β ε ≤ 1 := by
  have h : 0 ≤ (1 - α - ε) / (1 - β) := div_nonneg (by linarith) (by linarith)
  unfold onlineSaving
  linarith

end MatrixComplexity.SoftmaxSampling.OV
