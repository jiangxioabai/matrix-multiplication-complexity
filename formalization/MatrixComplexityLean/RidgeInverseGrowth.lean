import MatrixComplexityLean.RidgeInvertStep
import MatrixComplexityLean.RidgeFinite

/-! # Controlling the full recursion by the square exponent -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open AsymptoticCosts DeltaRule Filter
open scoped Topology

variable {n d s : ℕ} {a : ℝ}

abbrev ω := rankOmega 1 1 1

theorem omega_min : 2 ≤ ω := by
  simpa [one_add_one_eq_two] using (omega_pairs zero_le_one zero_le_one zero_le_one).1

theorem side_small (hu : a ≤ 1) (hn : 1 ≤ n) : side a n ≤ n :=
  Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hu).trans_eq
    (Real.rpow_one _))

theorem scaled_square (ha : 0 < a) (hu : a ≤ 1) : a*ω ≤ rankOmega a 1 a := by
  have hl := ((weighted_work_growth zero_le_one zero_le_one zero_le_one).reindex
    (side_growth ha.le) ha).lower
  refine le_of_lowerBound_of_admissible hl ((weighted_work_upper ha.le zero_le_one ha.le).reduce ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [weightedWork,side_unit,Nat.cast_le]
  exact rectWork_mono le_rfl (side_small hu hn) le_rfl

theorem level_bound {τ C : ℝ} (hτ : 2 ≤ τ) (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, 1 ≤ n → (rectWork n n n:ℝ) ≤ C * (n:ℝ)^τ) (k : ℕ) :
    (invCost k:ℝ) ≤ (6*C+4)*((2:ℝ)^k)^τ := by
  let q := (2:ℝ)^τ
  have hq : 4 ≤ q := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hτ
    norm_num [Real.rpow_two] at h
    exact h
  have hq' : 0 < q := by linarith
  have he (i : ℕ) : ((2:ℝ)^i)^τ = q^i := (Real.rpow_pow_comm (by norm_num) τ i).symm
  rw [he]
  induction k with
  | zero => simp [invCost]; linarith
  | succ k ih =>
    have hs := hb (2^k) (Nat.one_le_pow _ _ (by decide))
    push_cast at hs
    rw [he] at hs
    have hp : (2:ℝ)^k * 2^k ≤ q^k := by
      rw [← mul_pow,show (2:ℝ)*2 = 4 by norm_num]
      exact pow_le_pow_left₀ (by norm_num) hq _
    rw [invCost,pow_succ]
    push_cast
    have hx := mul_le_mul_of_nonneg_left (show 3 ≤ q by linarith)
      (by positivity : 0 ≤ (6*C+4)*q^k)
    linarith

theorem inversion_upper : Admissible (fun n => (inversionCost n:ℝ)) ω := by
  have h : Admissible (fun n => (rectWork n n n:ℝ)) ω := by
    simpa only [show weightedWork 1 1 1 = fun n => (rectWork n n n:ℝ) by funext n; simp [weightedWork]] using weighted_work_upper zero_le_one zero_le_one zero_le_one
  intro ε hε
  obtain ⟨C,hC,hb⟩ := admissible_iff_all_positive_sizes.mp h ε hε
  have ht := omega_min.trans (le_add_of_nonneg_right hε.le)
  refine ⟨(6*C+4)*2^(ω+ε),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply (level_bound ht hC.le hb (Nat.clog 2 n)).trans
  have hh : (2:ℕ)^Nat.clog 2 n ≤ 2*n := by
    rcases eq_or_lt_of_le hn with h|h
    · subst n; simp
    · have hk : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) h
      rw [← Nat.sub_add_cancel hk,pow_succ,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self (by norm_num) h).le
  rw [mul_assoc,← Real.mul_rpow (by norm_num) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hh) (by linarith)

end MatrixComplexity.RidgePrediction
