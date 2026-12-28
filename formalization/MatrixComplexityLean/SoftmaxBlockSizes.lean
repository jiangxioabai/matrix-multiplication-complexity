import MatrixComplexityLean.SoftmaxBlockReduction

/-!
# Uniform choices of block widths and integer replication counts

The only inputs to the dimension schedule are integers. We round
the bit length before dividing by the fixed block parameter. Both
vocabulary sizes are powers of two, so their prescribed dimensions
require no real arithmetic. The constant-factor rounding losses stay
explicit in the following estimates.
-/

noncomputable section

namespace MatrixComplexity.SoftmaxSampling.OV

open Filter RationalSampling

def blockBits (N h : ℕ) := roundedRatio (width N) h
def blockSize (N h : ℕ) := 2 ^ blockBits N h
def rate (h : ℕ) : ℝ := (h : ℝ)⁻¹

theorem blockSize_pos (N h : ℕ) : 0 < blockSize N h := pow_pos (by decide) _

theorem width_pow (k : ℕ) : width (2^k) = k := Nat.clog_pow 2 k (by decide)

theorem binary_dimension (k : ℕ) : dimension (2^k) = k^2 := by
  rw [dimension, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, ← Nat.cast_pow, Nat.ceil_natCast]

theorem bit_bounds (N h : ℕ) (hh : 0 < h) :
    width N ≤ blockBits N h * h ∧ blockBits N h * h < width N + h := by
  have hb := roundedRatio_bounds (width N) h hh
  have hp : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  have hl := (div_le_iff₀ hp).mp hb.1
  have hu := mul_lt_mul_of_pos_right hb.2 hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hu
  unfold blockBits
  constructor
  · exact_mod_cast hl
  · exact_mod_cast hu

theorem block_size_bounds {N h : ℕ} (hN : 0 < N) (hh : 0 < h) :
    (N : ℝ)^rate h ≤ blockSize N h ∧ (blockSize N h : ℝ) ≤ 2 * (N : ℝ)^rate h := by
  have hp : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hb := bit_bounds N h hh
  have hlow : N ≤ (blockSize N h)^h := by
    unfold blockSize
    rw [← pow_mul]
    exact (le_cover _).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hb.1)
  have hhigh : (blockSize N h)^h ≤ 2^h * N := by
    have hstep : 2 * 2^(blockBits N h * h) ≤ 2^(width N + h) := by
      rw [mul_comm, ← pow_succ]
      exact Nat.pow_le_pow_right (by decide) hb.2
    rw [pow_add] at hstep
    have hcov : 2 ^ width N < 2 * N := cover_lt_twice hN
    have hmul := Nat.mul_le_mul_right (2^h) hcov.le
    unfold blockSize
    rw [← pow_mul]
    nlinarith
  unfold rate
  constructor
  · apply le_of_pow_le_pow_left₀ hh.ne' (by positivity)
    rw [Real.rpow_inv_natCast_pow hp hh.ne']
    exact_mod_cast hlow
  · apply le_of_pow_le_pow_left₀ hh.ne' (by positivity)
    rw [mul_pow, Real.rpow_inv_natCast_pow hp hh.ne']
    exact_mod_cast hhigh

theorem block_count_bound {N h : ℕ} (hN : 0 < N) (hh : 0 < h) :
    (blockCount N (blockSize N h) : ℝ) ≤ 2 * (N : ℝ)^(1 - rate h) := by
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hN)
  have hγ : rate h ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ h from hh))
  have hpow : 1 ≤ (N : ℝ)^(1 - rate h) := Real.one_le_rpow hN1 (sub_nonneg.mpr hγ)
  have hb := (block_size_bounds hN hh).1
  calc
    _ ≤ ((N / blockSize N h : ℕ) : ℝ) + 1 := by exact_mod_cast (blockCount_le N (blockSize N h))
    _ ≤ (N : ℝ) / blockSize N h + 1 := add_le_add_left Nat.cast_div_le _
    _ ≤ (N : ℝ) / (N : ℝ)^rate h + 1 := add_le_add_left
      (div_le_div_of_nonneg_left hN'.le (by positivity) hb) _
    _ = (N : ℝ)^(1 - rate h) + 1 := by rw [Real.rpow_sub hN', Real.rpow_one]
    _ ≤ _ := by linarith

theorem eventually_width_ge (k : ℕ) : ∀ᶠ N : ℕ in atTop, k ≤ width N := by
  filter_upwards [eventually_ge_atTop (2^k)] with N h
  exact (width_pow k).symm.le.trans (Nat.clog_mono_right 2 h)

/-- The bit budget covers linear source dimensions even after a fixed
number of coordinate repetitions, with additional space for four tags. -/
theorem eventually_blocks_fit {h : ℕ} (hh : 0 < h) (C : ℕ) :
    ∀ᶠ N : ℕ in atTop, 2 ≤ blockSize N h ∧ C * width N + 4 ≤ (blockBits N h)^2 := by
  filter_upwards [eventually_width_ge ((C+4)*h*h)] with N hN
  have hlu := (bit_bounds N h hh).1
  have ha : (C+4)*h ≤ blockBits N h :=
    (Nat.mul_le_mul_right_iff hh).mp (hN.trans hlu)
  have ht : 1 ≤ blockBits N h := by nlinarith
  refine ⟨?_, ?_⟩
  · exact (show 2^1 ≤ 2^(blockBits N h) from Nat.pow_le_pow_right (by decide) ht)
  · have h₁ := Nat.mul_le_mul_right (blockBits N h) ha
    have h₂ := Nat.mul_le_mul_left C hlu
    have h₃ : 1 ≤ h * blockBits N h := Nat.mul_le_mul hh ht
    nlinarith

def replication (N h b c : ℕ) : ℕ :=
  2 ^ rationalReplicationExponent (blockBits N h + 1) b c

def taggedSize (N h b c : ℕ) := 2 * blockSize N h * replication N h b c

theorem tagged_size_pow (N h b c : ℕ) :
    taggedSize N h b c = replicatedVocabulary (blockBits N h + 1)
      (rationalReplicationExponent (blockBits N h + 1) b c) := by
  unfold taggedSize blockSize replication
  rw [replicatedVocabulary_eq, pow_succ, mul_comm 2]

theorem tagged_dimension (N h b c : ℕ) :
    blockBits N h ^ 2 ≤ dimension (taggedSize N h b c) := by
  rw [tagged_size_pow, replicatedVocabulary, binary_dimension]
  exact Nat.pow_le_pow_left (by omega) _

theorem greedy_dimension (N h : ℕ) :
    blockBits N h ^ 2 ≤ dimension (4 * blockSize N h) := by
  rw [blockSize, show 4 = (2 : ℕ)^2 from rfl, ← pow_add, binary_dimension]
  exact Nat.pow_le_pow_left (by omega) _

theorem tagged_size_bounds (N h b c : ℕ) {α : ℝ} (hb : b < c) (ha : α ≤ (b : ℝ) / c) :
    let β := (b : ℝ) / c
    (taggedSize N h b c : ℝ)^α ≤ replication N h b c ∧
    (taggedSize N h b c : ℝ) ≤ 2 * (2 : ℝ)^(1 / (1 - β)) * (blockSize N h : ℝ)^(1 / (1 - β)) := by
  let β := (b : ℝ) / c
  have hc : 0 < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ : β < 1 := (div_lt_one hc).mpr (by exact_mod_cast hb)
  have hbnd := rationalReplicationExponent_bounds (blockBits N h + 1) b c hb
  have hr := replication_size_bounds _ _ β hβ hbnd.1 hbnd.2
  rw [tagged_size_pow]
  constructor
  · rw [replication, Nat.cast_pow, Nat.cast_ofNat]
    exact replication_supports_alpha _ _ _ _ ha hr.1
  · apply le_of_lt
    have hu := hr.2
    rw [pow_succ, mul_comm _ (2 : ℝ), Real.mul_rpow (by norm_num) (by positivity),
      ← mul_assoc] at hu
    unfold blockSize
    push_cast
    exact hu

theorem rational_above {α ε : ℝ} (ha : 0 ≤ α) (ha' : α < 1) (he : 0 < ε) :
    ∃ b c : ℕ, b < c ∧ α ≤ (b : ℝ)/c ∧ (b : ℝ)/c < α + ε := by
  obtain ⟨q, hq, hu⟩ := exists_rat_btwn (lt_min ha' (show α < α + ε by linarith))
  have hp : 0 < q := Rat.cast_pos.mp (ha.trans_lt hq)
  have hnum := Rat.num_nonneg.mpr hp.le
  have hq' : (q : ℝ) = (q.num.toNat : ℝ) / q.den := by
    rw [Rat.cast_def, ← Int.cast_natCast q.num.toNat, Int.toNat_of_nonneg hnum]
  rw [hq'] at hq hu
  have hd : 0 < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  refine ⟨q.num.toNat, q.den, ?_, hq.le, (lt_min_iff.mp hu).2⟩
  exact_mod_cast (div_lt_one hd).mp (lt_min_iff.mp hu).1

end MatrixComplexity.SoftmaxSampling.OV
