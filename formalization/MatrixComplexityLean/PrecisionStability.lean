import MatrixComplexityLean.PrecisionPartials

/-! # Stability of a single covariance entry under simultaneous perturbations -/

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

theorem mean_values {w v u : Data I} (hu : ∀ i, |v i - u i| ≤ η) :
    |mean w v - mean w u| ≤ η := by
  rw [mean_zero w v 0,mean_zero w u 0,← map_sub]
  exact lineExpectation_abs_le _ _ _ _ _ hu

theorem cov_stable [DecidableEq I] {w z v u : Data I} (j : I) (he : 0 ≤ ε)
    (hw : ∀ i, |z i-w i| ≤ ε) (hu : ∀ i, |v i-u i| ≤ η)
    (hv : ∀ i, |v i| ≤ 1) : |cov z v (Pi.single j 1)-cov w u (Pi.single j 1)| ≤ 3*ε+2*η := by
  have hs (i : I) : |(Pi.single j 1 : Data I) i| ≤ 1 := by
    simp only [Pi.single_apply]; split <;> norm_num
  have hp : |prob z j - prob w j| ≤ ε := by
    rw [prob_single,prob_single]; exact stable w z _ he hs hw
  have hb : |prob w j| ≤ 1 := by rw [prob_single]; exact mean_abs _ _ hs
  have ha := (abs_sub (v j) (mean z v)).trans (add_le_add (hv j) (mean_abs z v hv))
  have hh : |mean z v - mean w u| ≤ ε+η := by
    rw [show mean z v - mean w u = (mean z v-mean w v)+(mean w v-mean w u) by ring]
    exact (abs_add_le _ _).trans (add_le_add (stable w z v he hv hw) (mean_values hu))
  have hu' : |(v j-mean z v)-(u j-mean w u)| ≤ η+(ε+η) := by
    rw [show (v j-mean z v)-(u j-mean w u) = (v j-u j)-(mean z v-mean w u) by ring]
    exact (abs_sub _ _).trans (add_le_add (hu j) hh)
  rw [cov_single,cov_single,show prob z j * (v j-mean z v) - prob w j * (u j-mean w u) =
    (prob z j-prob w j)*(v j-mean z v)+prob w j*((v j-mean z v)-(u j-mean w u)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hp ha (abs_nonneg _) he)
    (mul_le_mul hb hu' (abs_nonneg _) zero_le_one)).trans (by linarith)

theorem score_stable {x y : Data (Inputs n d)} (hx : x ∈ cube _) (hy : y ∈ cube _)
    (hd : ∀ i, |y i-x i| ≤ η) (i j : Fin n) : |score y i j-score x i j| ≤ d*(2*η) := by
  unfold score
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin d, 2*η := by
      refine Finset.sum_le_sum fun a _ => ?_
      let p := qPort (d:=d) i a
      let q := kPort (d:=d) j a
      rw [show y p*y q-x p*x q = (y p-x p)*y q+x p*(y q-x q) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact (add_le_add (mul_le_mul (hd p) (hy q) (abs_nonneg _) ((abs_nonneg _).trans (hd p)))
        (mul_le_mul (hx p) (hd q) (abs_nonneg _) zero_le_one)).trans (by ring_nf; exact le_rfl)
    _ = _ := by simp

end Mixed

end MatrixComplexity.AttentionPrecision
