import MatrixComplexityLean.PrecisionTiling

/-! # Border rank and the rectangular exponent at fixed dimensions -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}

open AsymptoticCosts DeltaRule Real
variable {c α : ℝ} {u : ℕ → ℝ}

open Hessian RidgePrediction

theorem rank_bound (hn : 2 ≤ n) (ha : 0 ≤ α) (hd : side α n ≤ d) :
    (n:ℝ)^rankOmega 1 α 1 ≤ bound n n d := by
  let D := Fintype.card (TensorCoordinates n d n)
  have hn0 : 0 < (n:ℝ) := by positivity
  apply RidgePrediction.remove_overhead (by positivity) (by positivity) (D+2)
  intro k hk
  obtain ⟨A⟩ := real_power (Hessian.transpose (Hessian.attained n n d)) k
  have hx : ((n^k:ℕ):ℝ)^α ≤ ↑(d^k) := by
    rw [Nat.cast_pow,← Real.rpow_pow_comm hn0.le,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) ((side_ge α n).trans (Nat.cast_le.mpr hd)) _
  have hy : ((n^k:ℕ):ℝ)^(1:ℝ) ≤ ↑(n^k) := by simp
  have hb := omega_finite zero_le_one ha zero_le_one (one_lt_pow₀ (show 1<n from hn) hk.ne') A hy hx hy
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,← Real.rpow_pow_comm hn0.le] at hb
  apply hb.trans
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have he : (4:ℝ) ≤ ((k:ℝ)+1)^2 := by nlinarith
  apply (mul_le_mul_of_nonneg_right he (by positivity :
    0 ≤ ((k:ℝ)+1)^D * (bound n n d:ℝ)^k)).trans
  exact le_of_eq (by rw [pow_add];ring)

theorem proposition_4_3 (hn : 2 ≤ n) (hd : 2 ≤ d) (ha : 0 < α) (hs : side α n ≤ d) :
    (n:ℝ)^rankOmega 1 α 1 ≤ bound n n d ∧ bound n n d ≤ 4*bound n (n-1) (d-1) :=
  ⟨rank_bound hn ha.le hs,bound_four hn hd⟩

end MatrixComplexity.AttentionPrecision
