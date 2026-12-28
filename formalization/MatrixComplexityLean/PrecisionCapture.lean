import MatrixComplexityLean.PrecisionPlanes

/-! # One graph for every subball on which the approximation holds -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


open Hessian Oscillation
namespace Mixed


abbrev Pattern (m h : ℕ) := ℕ × Grid (Rows (m+1) h) (Rows m h)

def valid (S : ℕ) (π : Pattern m h) :=
  π.1 ≤ S ∧ ∃ (l : ℕ) (G : Graph (Rows (m+1) h) (Rows m h) l), Legal G π.1 ∧ G.out = π.2

def samples (m h s : ℕ) :=
  width (Fintype.card (Zone m h)) (s+m + reference (m+1) (h+1)+1)

def spanSize (m h s : ℕ) (η : ℝ) := endPoint (samples m h s) η

def tracks (D : Set (Space m h)) (s : ℕ) (ε : ℝ) (π : Pattern m h) :=
  ∀ x η, 0 < η → Metric.ball x (spanSize m h s η) ⊆ D →
    ∃ y ∈ Metric.ball x (spanSize m h s η), ∃ z ∈ Hessian.image π.2 (6*π.1),
      ∀ i, ‖(block y i:ℂ) - z i‖ ≤ 16*(((m:ℝ)+1)*ε)/η^2

set_option maxHeartbeats 750000 in
theorem capture (kh : Khovanskii) {D : Set (Space m h)} (he : 0 < ε)
    (ha : Approximates D ε s) :
    ∃ π : Pattern m h, valid (s+m) π ∧ tracks D s ε π := by
  obtain ⟨l,P,o,hp,hr⟩ := scalar_approx ha
  obtain ⟨G,hg,hg'⟩ := entries_in_image P o
  refine ⟨(P.arithmeticCount,G.out),⟨hp,l,G,hg,rfl⟩,?_⟩
  intro x η hη hD
  let U := Metric.ball x (spanSize m h s η)
  let H (z : Zone m h) (y : Space m h) :=
    partialValue P o (row m h z.1) y - grad y z.1.1 z.1.2.succ
  let K (z : Zone m h) (y : Space m h) := obs P o y z - block y z
  have hE := error_work (o:=o) (V:=U) hp (fun y hy => (hr y (hD hy)).1)
  have h1 (i : Zone m h) : Partial U (fun y => P.eval y o - total y) (H i) (row m h i.1) :=
    fun y hy => ((entry_partial P o (row m h) (key m h) i.1 i.2 y (hr y (hD hy)).1).1).sub
      (q_grad y i.1.1 i.1.2.succ)
  have h2 (i : Zone m h) : Partial U (H i) (K i) (key m h i.2) :=
    fun y hy => ((entry_partial P o (row m h) (key m h) i.1 i.2 y (hr y (hD hy)).1).2).sub
      (k_mixed y i.1.1 i.1.2.succ i.2.1.succ i.2.2.succ)
  obtain ⟨y,hy,hz⟩ := point (x:=x) (r:=samples m h s) kh H K Metric.isOpen_ball hE h1 h2
    hη (by positivity : 0 < ((m:ℝ)+1)*ε) le_rfl (by exact Set.Subset.rfl)
    (fun y hy => (hr y (hD hy)).2)
  refine ⟨y,hy,_,hg' y,fun i => ?_⟩
  simpa only [K,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    using! hz i

end Mixed

end MatrixComplexity.AttentionPrecision
