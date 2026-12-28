import MatrixComplexityLean.PrecisionPartials
import MatrixComplexityLean.PrecisionMarker
import MatrixComplexityLean.PrecisionImage

/-! # The zero-tail input, the anchor key and the resulting matrix block -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


open Hessian Oscillation
namespace Mixed

abbrev Space (m h : ℕ) := Data (Inputs (m+1) (h+1))
abbrev Zone (m h : ℕ) := Block (m+1) m h

def anchor (h : ℕ) (u : Data (Fin (m+1))) (w : Data (Fin m)) : Space m h :=
  Sum.elim (Sum.elim
    (fun q => if q.2=0 then u q.1 else 0)
    (fun q => if q.2=0 then Fin.cases 0 w q.1 else 0))
    (fun j => if j=0 then 1/2 else 0)

def block (x : Space m h) (q : Zone m h) :=
  mixed x q.1.1 q.1.2.succ q.2.1.succ q.2.2.succ

variable (u : Data (Fin (m+1))) (w : Data (Fin m))

theorem anchor_half (hu : ∀ i, |u i| ≤ 1/2) (hw : ∀ j, |w j| ≤ 1/2)
    (i : Inputs (m+1) (h+1)) : |anchor h u w i| ≤ 1/2 := by
  rcases i with (⟨i,a⟩|⟨j,b⟩)|j
  · simp [anchor]; split <;> norm_num <;> apply hu
  · cases j using Fin.cases <;> simp [anchor]
    <;> split_ifs <;> norm_num <;> apply hw
  · simp [anchor]; split <;> norm_num

theorem anchor_score (i j : Fin (m+1)) :
    score (anchor h u w) i j = u i * Fin.cases 0 w j := by
  simp [score,anchor,qPort,kPort,Fin.sum_univ_succ]

theorem anchor_cov (i : Fin (m+1)) (j : Fin m) :
    cov (score (anchor h u w) i) (value (anchor h u w)) (Pi.single j.succ 1) =
      marker u w (i,j) := by
  have hz : 0 < 1 + ∑ j : Fin m, Real.exp (u i*w j) := by positivity
  rw [cov_single]
  simp [prob,mean,value,vPort,marker,weight,anchor_score,Fin.sum_univ_succ,
    show ∀ l, anchor h u w (vPort l) = if l=0 then 1/2 else 0 from fun _ => rfl,
    show ∀ l, anchor h u w (.inr l) = if l=0 then 1/2 else 0 from fun _ => rfl]
  <;> field_simp <;> ring

theorem anchor_block (i : Zone m h) : block (anchor h u w) i = embed (marker u w) i := by
  have hz : anchor h u w (qPort i.1.1 i.2.2.succ) = 0 := by simp [anchor,qPort]
  have hc (v : Data (Fin (m+1))) : cov (score (anchor h u w) i.1.1) v 0 = 0 := by
    simp [cov,mean]
  simp only [block,mixed,changeTerm,hz,Pi.single_zero,hc,zero_mul,mul_zero,add_zero,
    sub_zero,zero_add,Fin.succ_inj,embed]
  split
  · exact anchor_cov _ _ _ _
  · exact hc _

end Mixed

end MatrixComplexity.AttentionPrecision
