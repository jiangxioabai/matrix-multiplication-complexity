import MatrixComplexityLean.TrafficReverse
import MatrixComplexityLean.TrafficTriangle

/-! # Differentiating the sum of normalized outputs at a zero numerator -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

open AttentionPrecision (att mean value)
open ExactPolynomialAttention.JetCircuit (line line_zero)
variable [NeZero n]

def sensitivity (x : Data (Inputs n d)) (i : Fin n) (k : Fin d) :=
  ∑ j, Real.exp (score x i j) * x (kPort j k) * x (vPort j)

theorem row_change (x : Data (Inputs n d)) (p i j : Fin n) (k : Fin d) (t : ℝ) :
    score (line x (spike (qPort p k)) t) i j =
      score x i j + t * (if i=p then x (kPort j k) else 0) := by
  by_cases h : i=p
  · subst i
    simp [score,line,spike,qPort,kPort,ite_mul,add_mul,Finset.sum_add_distrib]
  · simp [score,line,spike,qPort,kPort,Ne.symm h,h]

theorem row_partial (x : Data (Inputs n d)) (p i : Fin n) (k : Fin d) (hz : num x i = 0) :
    HasDerivAt (fun t => att (line x (spike (qPort p k)) t) i)
      (if i=p then sensitivity x i k / den x i else 0) 0 := by
  let y := line x (spike (qPort p k))
  let δ := fun j => if i=p then x (kPort j k) else 0
  have he (j) : HasDerivAt (fun t => Real.exp (score (y t) i j))
      (Real.exp (score x i j) * δ j) 0 := by
    simp only [y,row_change]
    simpa [δ] using! (((hasDerivAt_id' (0:ℝ)).mul_const (δ j)).const_add (score x i j)).exp
  have ht : (fun t => num (y t) i) =
      (fun t => ∑ j, Real.exp (score (y t) i j) * x (vPort j)) := by
    funext t; simp only [num]
    exact Finset.sum_congr rfl fun j _ => by
      rw [show y t (vPort j) = x (vPort j) by simp [y,line,spike,qPort,vPort]]
  have hy : y 0 = x := line_zero _ _
  have hv := HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => (he j).mul_const (x (vPort j)))
  rw [← ht] at hv
  have hd : HasDerivAt (fun t => den (y t) i) _ 0 :=
    HasDerivAt.fun_sum (u:=Finset.univ) fun j _ => he j
  have h0 : den x i ≠ 0 := (positive x i).ne'
  have h := hv.div hd (by rw [hy];exact h0)
  rw [hy,hz,zero_mul,sub_zero] at h
  by_cases e : i=p
  · simp only [δ,if_pos e] at h ⊢
    convert h using 1
    · rfl
    unfold sensitivity
    field_simp
  · simp only [δ,if_neg e,mul_zero,zero_mul,Finset.sum_const_zero,zero_div] at h ⊢
    exact h

theorem total_partial (x : Data (Inputs n d)) (p : Fin n) (k : Fin d) (M : ℕ)
    (hz : ∀ i, num x i = 0) :
    HasDerivAt (fun t => totalAt (attention n d M) (line x (spike (qPort p k)) t))
      (sensitivity x p k / den x p) 0 := by
  simpa [totalAt,attention] using HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => row_partial x p i k (hz i))

end MatrixComplexity.Communication
