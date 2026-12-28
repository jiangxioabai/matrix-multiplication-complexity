import MatrixComplexityLean.RidgeRealPower
import MatrixComplexityLean.RidgeReductions

/-! # Real exponents from complex border rank with fixed-size tiling -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open DeltaRule DeltaRule.RectangularRankPowerProgram AsymptoticCosts Filter
open scoped Topology

variable {m k n r d : ℕ} {a : ℝ}

theorem remove_overhead {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) (D : ℕ)
    (h : ∀ k : ℕ, 0 < k → a^k ≤ ((k:ℝ)+1)^D * y^k) : a ≤ y := by
  have h0 : 0 < y := hy.lt_of_ne (by intro he; have := h 1 (by decide); simp [← he] at this; linarith)
  by_contra! he
  have hq : 1 < a/y := (one_lt_div h0).mpr he
  have hq0 := zero_lt_one.trans hq
  obtain ⟨k,hk,hl⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) D hq).bound
      (show (0:ℝ) < 1/(2*2^D) by positivity))).exists
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hle : (k:ℝ)^D ≤ 1/(2*2^D)*(a/y)^k := by
    simpa [Real.norm_eq_abs,abs_of_pos ha,abs_of_pos h0] using hl
  have hu : (a/y)^k ≤ (2:ℝ)^D*(k:ℝ)^D := by
    rw [div_pow,← mul_pow]
    exact (div_le_iff₀ (by positivity)).mpr
      ((h k hk).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)))
  have hm := mul_le_mul_of_nonneg_left hle (show (0:ℝ) ≤ 2^D by positivity)
  have hh : (2:ℝ)^D*(1/(2*2^D)*(a/y)^k) = (a/y)^k/2 := by field_simp
  linarith [pow_pos hq0 k]


theorem tiled_lower {u v : ℕ} (h : Border (target m k) r)
    (hn : 1 < n) (ha : 0 ≤ a) (hm : (n:ℝ)^a ≤ ↑(m*u)) (hk : n ≤ k*v) :
    (n:ℝ)^rankOmega a 1 a ≤ ↑(r*(u*u*v)) := by
  let D := Fintype.card (TensorCoordinates m k m)
  have hn0 : 0 < (n:ℝ) := by positivity
  apply remove_overhead (by positivity) (by positivity) (D+2)
  intro d hd
  obtain ⟨A⟩ := real_power h d
  let B := rectangularCoefficientProduct A (entrywiseRectangularCoefficients (u^d) (v^d) (u^d))
  have hx : ((n^d : ℕ):ℝ)^a ≤ ↑(m^d*u^d) := by
    rw [Nat.cast_pow,← Real.rpow_pow_comm hn0.le,← mul_pow,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hm _
  have hy : ((n^d : ℕ):ℝ)^(1:ℝ) ≤ ↑(k^d*v^d) := by
    rw [Real.rpow_one,← mul_pow]
    exact_mod_cast Nat.pow_le_pow_left hk d
  have hb := omega_finite ha zero_le_one ha (one_lt_pow₀ hn hd.ne') B hx hy hx
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,← Real.rpow_pow_comm hn0.le] at hb
  apply hb.trans
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have he : (4:ℝ) ≤ ((d:ℝ)+1)^2 := by nlinarith
  change 4 * (((d:ℝ)+1)^D * (r:ℝ)^d) * ((u:ℝ)^d * (u:ℝ)^d * (v:ℝ)^d) ≤ _
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ ((d:ℝ)+1)^D * (r:ℝ)^d))
    (by positivity : 0 ≤ (u:ℝ)^d * (u:ℝ)^d * (v:ℝ)^d)).trans
  simp only [Nat.cast_mul,pow_add,mul_pow]
  exact le_of_eq (by ring)

theorem border_exponent (hn : 1 < n) (ha : 0 ≤ a)
    (h : Border (target (side a n) n) r) :
    (n:ℝ)^rankOmega a 1 a ≤ r := by
  simpa using tiled_lower (u:=1) (v:=1) h hn ha (by simpa using side_ge a n) (by simp)

def tiles : ℕ := 32*32*8

theorem rectangular_lower (hn : 1 < n) (ha : 0 ≤ a) (hnd : side a n ≤ n)
    (hd : 16 ≤ side a n) (h : Border (target (side a n/16) (n/4)) r) :
    (n:ℝ)^rankOmega a 1 a ≤ (tiles:ℝ)*r := by
  have ht := tiled_lower (u:=32) (v:=8) h hn ha
    ((side_ge a n).trans (Nat.cast_le.mpr (by omega))) (by omega)
  rw [Nat.cast_mul,mul_comm] at ht
  exact ht

theorem square_lower (hn : 3 ≤ n) (h : Border (target (n/3) (n/3)) r) :
    (n:ℝ)^rankOmega 1 1 1 ≤ (tiles:ℝ)*r := by
  have ht := tiled_lower (n:=n) (a:=1) (u:=32) (v:=8) h (by omega) zero_le_one
    (by rw [Real.rpow_one]; exact Nat.cast_le.mpr (by omega)) (by omega)
  rw [Nat.cast_mul,mul_comm] at ht
  exact ht

end MatrixComplexity.RidgePrediction
