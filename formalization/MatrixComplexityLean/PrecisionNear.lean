import MatrixComplexityLean.PrecisionStability
import MatrixComplexityLean.PrecisionAnchor

/-! # The mixed block is stable throughout the small ball about a marker -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


open Hessian Oscillation
namespace Mixed


variable {u : Data (Fin (m+1))} {w : Data (Fin m)}

theorem marker_ball (hu : ∀ i, |u i| ≤ 1/2) (hw : ∀ j, |w j| ≤ 1/2) (hh : η ≤ 1/2) :
    Metric.ball (anchor h u w) η ⊆ cube _ := by
  intro y hy i
  have hp := (Metric.mem_ball.mp hy)
  have hd := (dist_pi_lt_iff (dist_nonneg.trans_lt hp)).mp hp i
  rw [Real.dist_eq] at hd
  linarith [abs_sub_abs_le_abs_sub (y i) (anchor h u w i),anchor_half u w hu hw i]

theorem block_near (hu : ∀ i, |u i| ≤ 1/2) (hw : ∀ j, |w j| ≤ 1/2) (hh : η ≤ 1/2)
    {y : Space m h} (hy : y ∈ Metric.ball (anchor h u w) η) (q : Zone m h) :
    |block y q - embed (marker u w) q| ≤ (6*((h:ℝ)+1)+5)*η := by
  rcases q with ⟨⟨i,a⟩,j,b⟩
  let x := anchor h u w
  have he : 0 < η := dist_nonneg.trans_lt (Metric.mem_ball.mp hy)
  have h1 := marker_ball hu hw hh hy
  have h0 : x ∈ cube _ := marker_ball hu hw hh (Metric.mem_ball_self he)
  have hd (l) : |y l - x l| ≤ η := by
    simpa [Real.dist_eq,x] using ((dist_pi_lt_iff he).mp (Metric.mem_ball.mp hy) l).le
  have hq : |y (qPort i b.succ)| ≤ η := by simpa [x,anchor,qPort] using hd (qPort i b.succ)
  have hz (l) : |(Pi.single j.succ (y (qPort i b.succ)) : Data (Fin (m+1))) l| ≤ η := by
    simp only [Pi.single_apply]; split
    · exact hq
    · simpa using he.le
  have hr := change_bound (score y i) (value y) (col y a.succ) _ he.le
    (fun l => h1 (vPort l)) (fun l => h1 (kPort l a.succ)) hz
  have hc := cov_stable j.succ (by positivity : 0 ≤ ((↑(h+1:ℕ):ℝ)*(2*η)))
    (score_stable h0 h1 hd i) (v:=value y) (u:=value x)
    (fun l => hd (vPort l)) (fun l => h1 (vPort l))
  have ha := anchor_cov (h:=h) u w i j
  change cov (score x i) (value x) (Pi.single j.succ 1) = _ at ha
  rw [ha] at hc
  push_cast at hc
  simp only [block,mixed,embed,Fin.succ_inj]
  split
  · rw [add_sub_assoc]
    exact (abs_add_le _ _).trans ((add_le_add hr hc).trans (by linarith))
  · simp only [sub_zero,show cov (score y i) (value y) 0 = 0 by simp [cov,mean],add_zero]
    exact hr.trans (by nlinarith [mul_nonneg (Nat.cast_nonneg h (α:=ℝ)) he.le])

end Mixed

end MatrixComplexity.AttentionPrecision
