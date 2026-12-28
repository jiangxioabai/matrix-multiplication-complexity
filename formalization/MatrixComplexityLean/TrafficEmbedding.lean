import MatrixComplexityLean.TrafficPrepare

/-! # Turning an arbitrary attention schedule into a matrix product schedule -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable [NeZero n]

def projectCost (n r s d M T : ℕ) :=
  (n*r*2+n*r*3) + ((n*d+n*d+n)*2 + 20*(T+M)) + n*s*3

def projectionTarget (n r s M : ℕ) := mm n r s (100*M)

theorem projection_job (b : Bool) (e : Pairing n r s d) (h : ComputesIO (attention n d M) T) (hm : 0 < M) :
    Job (projectionTarget n r s M) (range coord)
      (ports (fun x (i : Rows n s) => projected (r:=r) b x i.1 i.2)) (projectCost n r s d M T) := by
  let Q := projectionTarget n r s M
  have he : Q.mem = 100*M := rfl
  obtain ⟨g,hg,hg'⟩ := reverse_job (Q:=Q) (q:=attention n d M)
    (ρ:=arrangeAt e b) (fun _ _ => mem_univ _) isOpen_univ
    (by change 5*(2*M)+7 ≤ 100*M; omega) hm h
  have hi (x i) : g x i = partials (attention n d M) (arrangeAt e b x) i :=
    (hg' x (mem_univ _) i).deriv.symm
  have hp := (prepare (Q:=Q) e b (by omega)).seq (hg.relax subset_union_right Subset.rfl le_rfl)
  have hs := (row_job (Q:=Q) (r:=r) b (by omega)).both hp
  have hl := Cheap.family (q:=Q) (k:=2) (p:=fun (i : Rows n s) x => projected b x i.1 i.2)
    (by omega) (fun i => last_entry e b M g hi i.1 i.2)
  apply hs.seq
  exact hl.relax subset_union_right Subset.rfl (by simp [Rows])

theorem projection_difference (x : Data (Raw n r s)) (i : Rows n s) :
    matrixMap (Fin n) (Fin r) (Fin s) x i = projected true x i.1 i.2 - projected false x i.1 i.2 := by
  rw [matrixMap,projected,projected,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [posL,keyMatrix,shiftEntry];ring

/-- Corollary 4.3. The affine correction is implemented by two positive
instances. For each scalar x, both 1+x²+x and 1+x² are strictly positive. -/
theorem reduce_attention (hr : 1 ≤ r) (hs : 1 ≤ s) (hd : r+s ≤ d) (hn : 2*r ≤ n)
    (hm : 0 < M) (h : ComputesIO (attention n d M) T) :
    ComputesIO (mm n r s (100*M)) (100*(T+M+n*d)) := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin r × Bool) (β:=Fin n)
    (by simp;omega)
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin r ⊕ Fin s) (β:=Fin d)
    (by simpa using hd)
  let e : Pairing n r s d := ⟨a,b⟩
  let Q := projectionTarget n r s M
  let P (b : Bool) (x : Data (Raw n r s)) (i : Rows n s) := projected b x i.1 i.2
  have he := (projection_job true e h hm).both (projection_job false e h hm)
  have hlast (i : Rows n s) : Cheap Q (ports (P true) ∪ ports (P false)) 2
      (fun x => Q.result x i) := by
    have h1 : (fun x => Q.result x i) = (fun x => P true x i) - (fun x => P false x i) :=
      funext fun x => projection_difference x i
    rw [h1]
    apply pair_cheap (f:=fun x => P true x i) (g:=fun x => P false x i)
      (Or.inl ⟨i,rfl⟩) (Or.inr ⟨i,rfl⟩)
    exact ((Local.skip (Or.inl rfl)).sub (Local.skip (Or.inr rfl))).space (by decide)
  have hi := Cheap.family (p:=fun i x => Q.result x i) (k:=2) (by change _ ≤ 100*M;omega) hlast
  have ht := Job.finish (q:=Q) (by change 0 < 100*M;omega)
    (he.seq (hi.relax subset_union_right Subset.rfl le_rfl))
  obtain ⟨R,t,hrun,hR,hb⟩ := ht
  refine ⟨_,_,hrun,hR,hb.trans ?_⟩
  change _ + Fintype.card (Rows n s)*2 ≤ _
  simp only [Rows,Fintype.card_prod,Fintype.card_fin,projectCost]
  nlinarith [Nat.mul_le_mul_left n (show r ≤ d by omega), Nat.mul_le_mul_left n
    (show s ≤ d by omega), Nat.le_mul_of_pos_right n (show 0 < d by omega)]

end MatrixComplexity.Communication
