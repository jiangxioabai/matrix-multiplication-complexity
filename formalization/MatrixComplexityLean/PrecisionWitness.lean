import MatrixComplexityLean.PrecisionModel

/-! # A balanced pair of indistinguishable query rows -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


open Real

theorem balanced (n : ℕ) :
    ∃ (v : Data (Fin n)) (r z : ℝ), (∀ i, |v i| ≤ 1) ∧ 0 ≤ r ∧ (2 ≤ n → 1 ≤ r) ∧
      0 ≤ z ∧ z ≤ 1 ∧ ∀ f : ℝ → ℝ, (∑ i, f (v i)) = r*(f 1 + f (-1)) + z*f 0 := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0,0,0,by simp⟩
  | one => exact ⟨0,0,1,by simp⟩
  | more n ih _ =>
    obtain ⟨v,r,z,hv,hr,_,hz,hu,hf⟩ := ih
    refine ⟨Fin.cons 1 (Fin.cons (-1) v),r+1,z,?_,by linarith,fun _ => by linarith,hz,hu,?_⟩
    · intro i
      refine Fin.cases (by simp) (fun j => ?_) i
      refine Fin.cases (by simp) (fun k => ?_) j
      simpa using hv k
    · intro f
      simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,hf]
      ring

theorem tanh_ratio (x : ℝ) : tanh (x/2) = (exp x-1)/(exp x+1) := by
  rw [tanh_eq,exp_neg,show exp x = exp (x/2)^2 by rw [sq,← exp_add,add_halves]]
  field_simp

theorem large_mean (L r z : ℝ) (hl : 0 ≤ L) (hr : 1 ≤ r) (hz : 0 ≤ z) (hu : z ≤ 1) :
    tanh (L/2) ≤ r*(exp L-exp (-L))/(r*(exp L+exp (-L))+z) := by
  rw [tanh_ratio,exp_neg]
  have ht := one_le_exp_iff.mpr hl
  have hr' : 0 < r := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 0 ≤ (exp L - 1)*(2*r-z) := mul_nonneg (by linarith) (by linarith)
  have hp := exp_pos L
  field_simp
  nlinarith only [mul_nonneg h hp.le]

def exampleRow (i : Fin n) (U : Finset (Fin d)) (v : Data (Fin n)) (t : ℝ) :
    Data (Inputs n d) :=
  Sum.elim (Sum.elim (fun a => if a.1=i ∧ a.2 ∈ U then t else 0)
    (fun a => if a.2 ∈ U then v a.1 else 0)) v

theorem example_mem (i : Fin n) (U : Finset (Fin d)) (v : Data (Fin n)) (hv : ∀ i, |v i| ≤ 1)
    {t : ℝ} (ht : |t| ≤ 1) : exampleRow i U v t ∈ cube _ := by
  rintro ((⟨j,k⟩|⟨j,k⟩)|j)
  · simp [exampleRow]; split <;> simp [ht]
  · simp [exampleRow]; split <;> simp [hv]
  · exact hv j

theorem example_att (i : Fin n) (U : Finset (Fin d)) (v : Data (Fin n)) (t r z : ℝ)
    (hf : ∀ f : ℝ → ℝ, (∑ j, f (v j)) = r*(f 1 + f (-1)) + z*f 0) :
    att (exampleRow i U v t) i =
      r*(exp (U.card*t)-exp (-(U.card*t))) / (r*(exp (U.card*t)+exp (-(U.card*t)))+z) := by
  have he (j) : score (exampleRow i U v t) i j = U.card*t*v j := by
    simp [score,qPort,kPort,exampleRow,ite_mul,mul_ite,← Finset.sum_filter,mul_assoc]
  unfold att mean
  simp only [he]
  change (∑ j, exp (U.card*t*v j) * v j) / _ = _
  rw [hf (fun x => exp (U.card*t*x)*x),hf (fun x => exp (U.card*t*x))]
  simp [sub_eq_add_neg]

end MatrixComplexity.AttentionPrecision
