import MatrixComplexityLean.SeedPriceAllSamples

/-! # A usable binomial bound for the simultaneous measurement condition -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Accounting
open Deck Geometry
variable [Fintype A] [Fintype X] [Fintype I] [Fintype J]
  {R : ℝ} {W V : SpaceV I} {D : X → I → ℝ}
open Real
variable {Z t : ℝ}

theorem binomial (hZ : 0 < Z) (h : (n:ℝ) ≤ Z*k) :
    (Nat.choose n k:ℝ) ≤ (Z*exp 1)^k := by
  by_cases hk : k ≤ n
  · have ht : Z⁻¹^k*(Nat.choose n k:ℝ) ≤ (Z⁻¹+1)^n := by
      rw [add_pow]
      have hh := Finset.single_le_sum
        (f:=fun m => Z⁻¹^m * (1:ℝ)^(n-m) * (Nat.choose n m:ℝ))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      simpa using hh
    have hu : (Z⁻¹+1)^n ≤ (exp 1)^k := by
      apply (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _).trans
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp,mul_one,
        ← div_eq_mul_inv,div_le_iff₀ hZ,mul_comm]
      exact h
    rw [inv_pow] at ht
    rw [mul_pow]
    exact (inv_mul_le_iff₀ (by positivity)).mp (ht.trans hu)
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
  positivity

theorem condition (hr : 1 ≤ R) (hZ : 0 < Z) (hk : 0 < k) (hw : (n:ℝ) ≤ Z*k)
    (ht : (s:ℝ) + t*k ≤ k) (h : 2*(Z*exp 1) < R^t) :
    (Nat.choose n k:ℝ)*((2/R)^k*R^s) < 1 := by
  have hp := zero_lt_one.trans_le hr
  have hu : (2*(Z*exp 1))^k * R^s < R^k := by
    have he : (R^t)^k * R^s ≤ R^k := by
      rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast R s,← Real.rpow_add hp,
        ← Real.rpow_natCast R k]
      exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h (by positivity)
      hk.ne') (by positivity)) he
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (binomial hZ hw) (by positivity))
  rw [div_pow]
  field_simp
  simpa [mul_pow,mul_comm,mul_left_comm,mul_assoc] using hu

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
