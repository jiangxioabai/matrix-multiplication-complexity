import MatrixComplexityLean.PrecisionScalar
import MatrixComplexityLean.PrecisionAnchor

/-! # The mixed derivative measured on the grid is a shared graph output -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


open Hessian Oscillation
namespace Mixed


variable [DecidableEq X]

def leaf (u : I → X) : Leaf X I := fun x i => decide (x = u i)

theorem leaf_dir (u : I → X) (i : I) (x : X) :
    dir (leaf u) x i = (Pi.single (u i) 1 : Data X) x := by simp [dir,leaf,Pi.single_apply]

def partialValue (P : Program X l) (o : Fin l) (p : X) (x : Data X) :=
  deriv (fun t => P.eval (axis x p t) o) 0

def entry (P : Program X l) (o : Fin l) (u : I → X) (v : J → X) (i : I) (j : J)
    (x : Data X) := (P.evalJet x (dir (leaf u)) (dir (leaf v)) o).mixed i j

theorem entry_partial (P : Program X l) (o : Fin l) (u : I → X) (v : J → X)
    (i : I) (j : J) (x : Data X) (hr : P.StandardRegularAt x) :
    HasDerivAt (fun t => P.eval (axis x (u i) t) o) (partialValue P o (u i) x) 0 ∧
    HasDerivAt (fun t => partialValue P o (u i) (axis x (v j) t)) (entry P o u v i j x) 0 := by
  have H := P.evalJet_realizes x (dir (leaf u)) (dir (leaf v)) i j
    (P.hasDerivativeDataAt_of_standardRegularAt x hr) o
  constructor
  · apply DifferentiableAt.hasDerivAt
    simpa [leaf_dir,axis] using! H.left.differentiableAt
  · have he (s t : ℝ) : (fun z => x z + s*dir (leaf u) z i + t*dir (leaf v) z j) =
        axis (axis x (v j) t) (u i) s := by
      funext z
      simp only [axis,leaf_dir]
      ring
    have h := H.mixed
    simp only [leftSlope,he] at h
    exact h

def row (m h : ℕ) (q : Rows (m+1) h) : Inputs (m+1) (h+1) := qPort q.1 q.2.succ
def key (m h : ℕ) (q : Rows m h) : Inputs (m+1) (h+1) := kPort q.1.succ q.2.succ

variable {P : Program (Inputs (m+1) (h+1)) l} {o : Fin l}

def obs (P : Program (Inputs (m+1) (h+1)) l) (o : Fin l) (x : Space m h) (z : Zone m h) :=
  entry P o (row m h) (key m h) z.1 z.2 x

theorem entries_in_image (P : Program (Inputs (m+1) (h+1)) l) (o : Fin l) :
    ∃ G, Legal (n:=l) (I:=Rows (m+1) h) (J:=Rows m h) G P.arithmeticCount ∧
      ∀ x, (fun i => (obs P o x i:ℂ)) ∈ Hessian.image G.out (6*P.arithmeticCount) := by
  obtain ⟨G,hg,hf⟩ := construct P (leaf (row m h)) (leaf (key m h))
  refine ⟨G,hg,fun x => ?_⟩
  obtain ⟨c,_,_,hc⟩ := hf x (Pi.single o 1)
  have he : obs P o x = fun i => (G.out i).ev c := by
    funext i
    simpa only [obs,entry,Pi.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,if_true] using! (hc i.1 i.2).symm
  rw [he]
  exact in_image (fun i => (hg.small.out i).1) c

end Mixed

end MatrixComplexity.AttentionPrecision
