import MatrixComplexityLean.PrecisionCovariance

/-! # The full mixed partial of the exact scalar target -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


open Oscillation
namespace Mixed
variable [NeZero n]

def total (x : Data (Inputs n d)) := ∑ i, att x i
def col (x : Data (Inputs n d)) (a : Fin d) (j : Fin n) := x (kPort j a)
def grad (x : Data (Inputs n d)) (i : Fin n) (a : Fin d) :=
  cov (score x i) (value x) (col x a)

def mixed (x : Data (Inputs n d)) (i : Fin n) (a : Fin d) (j : Fin n) (b : Fin d) :=
  changeTerm (score x i) (value x) (col x a) (Pi.single j (x (qPort i b))) +
    cov (score x i) (value x) (if a=b then Pi.single j 1 else 0)

variable (x : Data (Inputs n d)) (i : Fin n) (a : Fin d) (j : Fin n) (b : Fin d)

theorem q_score (t : ℝ) (l : Fin n) :
    score (axis x (qPort i a) t) l =
      if l=i then (fun j => score x i j+t*col x a j) else score x l := by
  split
  · subst l
    funext j
    simp [score,axis,Pi.single_apply,qPort,kPort,add_mul,Finset.sum_add_distrib,
      mul_ite,ite_mul,col]
  · rename_i h
    funext j
    simp [score,axis,Pi.single_apply,qPort,kPort,h]

theorem k_score (t : ℝ) : score (axis x (kPort j b) t) i =
    fun l => score x i l + t*(Pi.single j (x (qPort i b)) : Data (Fin n)) l := by
  funext l
  by_cases h : l=j
  · subst l
    simp [score,axis,Pi.single_apply,qPort,kPort,mul_add,Finset.sum_add_distrib,
      mul_ite,ite_mul]
    <;> ring
  · simp [score,axis,Pi.single_apply,qPort,kPort,h]

theorem k_col (t : ℝ) : col (axis x (kPort j b) t) a =
    fun l => col x a l + t*(if a=b then Pi.single j 1 else (0:Data (Fin n))) l := by
  funext l
  simp [axis,col,kPort,Pi.single_apply]
  split_ifs <;> simp_all

theorem q_grad : HasDerivAt (fun t => total (axis x (qPort i a) t)) (grad x i a) 0 := by
  have h (l : Fin n) : HasDerivAt (fun t => att (axis x (qPort i a) t) l)
      (if l=i then grad x i a else 0) 0 := by
    have he (t) : value (axis x (qPort i a) t) = value x := by
      funext j; simp [value,axis,Pi.single_apply,vPort,qPort]
    simp_rw [att,he,q_score]
    by_cases hl : l=i
    · simp only [hl,if_true]
      exact mean_deriv _ _ _
    · simp only [if_neg hl]
      exact hasDerivAt_const _ _
  simpa [total] using! HasDerivAt.fun_sum (u:=Finset.univ) (fun l _ => h l)

theorem k_mixed : HasDerivAt (fun t => grad (axis x (kPort j b) t) i a) (mixed x i a j b) 0 := by
  have he (t) : value (axis x (kPort j b) t) = value x := by
    funext l; simp [value,axis,Pi.single_apply,vPort,kPort]
  simp_rw [grad,he,k_score,k_col]
  exact cov_shift _ _ _ _ _

end Mixed

end MatrixComplexity.AttentionPrecision
