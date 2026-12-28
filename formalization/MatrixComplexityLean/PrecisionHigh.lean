import MatrixComplexityLean.PrecisionExplicit
import MatrixComplexityLean.SoftmaxAsymptotics
import MatrixComplexityLean.PrecisionExponent
import MatrixComplexityLean.PrecisionRegimes

/-! # From fixed-size border bounds to the sharp exponent at high precision -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}

open AsymptoticCosts DeltaRule Real
variable {c α : ℝ} {u : ℕ → ℝ}

open Hessian Oscillation
variable {W : ℕ → ℕ}

theorem enough (ha : 0 < α) : ∀ᶠ n in atTop, 2 ≤ side α n := by
  filter_upwards [((side_growth ha.le).tendsto ha).eventually_ge_atTop 2] with n hd
  exact_mod_cast hd

theorem high_growth (ha : 0 < α)
    (hw : ∀ᶠ n in atTop, W n ≤ rectWork n (side α n) n + 4*n*n+n)
    (hl : ∀ᶠ n in atTop, bound n (n-1) (side α n-1) ≤ 14*(W n+n-1)) :
    PowerGrowth (fun n => (W n:ℝ)) (rankOmega 1 α 1) := by
  refine ⟨high_upper ha.le hw,lowerBound_of_scaled_bound (by norm_num : (0:ℝ)<112) ?_⟩
  filter_upwards [hl,enough ha,eventually_ge_atTop 112] with n h hd hn
  have h1 : (112:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨ha',hb⟩ := proposition_4_3 (by omega : 2 ≤ n) hd ha le_rfl
  have hu : bound n n (side α n) ≤ 56*(W n+n) := by omega
  have hr : (n:ℝ)^rankOmega 1 α 1 ≤ 56*((W n:ℝ)+n) :=
    ha'.trans (by exact_mod_cast hu)
  have h2 := Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ n)
    (omega_pairs zero_le_one ha.le zero_le_one).2.2
  rw [Real.rpow_add (by linarith : (0:ℝ)<n),Real.rpow_one] at h2
  nlinarith

theorem border_growth (ar : Arcs) (kh : Khovanskii)
    (hz : Heintz) (ha : 0 < α) (hu : α ≤ 1)
    (D : ∀ n, Set (Data (Inputs n (side α n))))
    (hi : ∀ᶠ n in atTop, (interior (D n)).Nonempty) :
    PowerGrowth (fun n => (border (D n):ℝ)) (rankOmega 1 α 1) := by
  apply high_growth ha
  · filter_upwards [eventually_gt_atTop 0] with n hn
    letI : NeZero n := ⟨hn.ne'⟩
    exact border_le _
  · filter_upwards [enough ha,hi,eventually_ge_atTop 2] with n hd hi' hn
    exact theorem_4_1 ar kh hz hn hd _ hi'

theorem finite_growth (ar : Arcs) (kh : Khovanskii)
    (hz : Heintz) (ha : 0 < α) (hu : α ≤ 1)
    (he : ∀ᶠ n in atTop, 0 < u n ∧ u n ≤ threshold n) :
    PowerGrowth (fun n => (cost (cube (Inputs n (side α n))) (u n):ℝ)) (rankOmega 1 α 1) := by
  apply high_growth ha
  · filter_upwards [eventually_gt_atTop 0,he] with n hn he'
    letI : NeZero n := ⟨hn.ne'⟩
    exact (exact_approx _ he'.1.le).bound
  · filter_upwards [enough ha,he,eventually_ge_atTop 1] with n hd he' hn
    have hh : side α n ≤ n := Nat.ceil_le.mpr
      ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hu).trans_eq (Real.rpow_one _))
    exact theorem_4_2 ar kh hz hd hh he'.1 he'.2

theorem high (ar : Arcs) (kh : Khovanskii)
    (hz : Heintz) (he : ∀ᶠ n in atTop, 0 < u n ∧ u n ≤ threshold n) :
    PowerGrowth (fun n => (cost (cube (Inputs n n)) (u n):ℝ)) (rankOmega 1 1 1) := by
  have h := finite_growth ar kh hz zero_lt_one le_rfl he
  have hh : side 1 = id := funext side_unit
  rw [hh] at h
  exact h

end MatrixComplexity.AttentionPrecision
