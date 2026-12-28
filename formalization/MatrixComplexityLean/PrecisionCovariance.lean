import MatrixComplexityLean.PrecisionPoint

/-! # Differentiating tilted expectations and controlling the remainder -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


open Oscillation
namespace Mixed
variable [Fintype I] [Nonempty I]

def cov (w v u : Data I) := mean w (fun j => v j * u j) - mean w v * mean w u

def changeTerm (w v u z : Data I) :=
  cov w (fun j => v j*u j) z - (cov w v z * mean w u + mean w v * cov w u z)

theorem cov_eq (w v u : Data I) : cov w v u = firstMoment w u v 0 := by
  simp only [cov,firstMoment,← mean_zero]

theorem change_bound (w v u z : Data I) (he : 0 ≤ ε) (hv : ∀ j, |v j| ≤ 1)
    (hu : ∀ j, |u j| ≤ 1) (hz : ∀ j, |z j| ≤ ε) : |changeTerm w v u z| ≤ 3*ε := by
  have h (a : Data I) (ha : ∀ j, |a j| ≤ 1) : |cov w a z| ≤ ε := by
    rw [cov_eq]; exact first_abs w a z 0 he ha hz
  have hp (j) : |v j*u j| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (hv j) (abs_nonneg _) (hu j)
  apply (abs_sub _ _).trans
  apply le_trans (add_le_add (h _ hp) (abs_add_le _ _))
  rw [abs_mul,abs_mul]
  exact le_trans (add_le_add_right (add_le_add (mul_le_mul (h _ hv) (mean_abs w u hu)
    (abs_nonneg _) he) (mul_le_mul (mean_abs w v hv) (h _ hu) (abs_nonneg _) zero_le_one)) ε)
    (by linarith)

theorem mean_deriv (w v u : Data I) :
    HasDerivAt (fun t => mean (fun j => w j + t*u j) v) (cov w v u) 0 := by
  simp_rw [mean_line,cov_eq]
  exact lineExpectation_hasDerivAt _ _ _ _

theorem cov_deriv (w v u z : Data I) :
    HasDerivAt (fun t => cov (fun j => w j + t*z j) v u) (changeTerm w v u z) 0 := by
  simpa [cov,changeTerm] using! (mean_deriv w (fun j => v j*u j) z).sub
    ((mean_deriv w v z).mul (mean_deriv w u z))

theorem cov_shift (w v u z r : Data I) :
    HasDerivAt (fun t => cov (fun j => w j+t*z j) v (fun j => u j+t*r j))
      (changeTerm w v u z + cov w v r) 0 := by
  have he (t : ℝ) (a : Data I) : cov a v (fun j => u j+t*r j) = cov a v u + t * cov a v r := by
    have hm (b c : Data I) : mean a (fun j => b j+t*c j) = mean a b+t*mean a c := by
      simp only [mean_sum,Finset.mul_sum,mul_add,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    unfold cov
    simp_rw [mul_add,mul_left_comm (v _) t]
    rw [hm,hm]
    ring
  simp_rw [he]
  simpa using! (cov_deriv w v u z).add ((hasDerivAt_id' (0:ℝ)).mul (cov_deriv w v r z))

theorem cov_single [DecidableEq I] (w v : Data I) (j : I) :
    cov w v (Pi.single j 1) = prob w j * (v j - mean w v) := by
  simp [cov,mean_sum,Pi.single_apply,mul_ite,ite_mul]
  <;> ring

theorem prob_single [DecidableEq I] (w : Data I) (j : I) :
    prob w j = mean w (Pi.single j 1) := by
  simp [mean_sum,Pi.single_apply,mul_ite]

end Mixed

end MatrixComplexity.AttentionPrecision
