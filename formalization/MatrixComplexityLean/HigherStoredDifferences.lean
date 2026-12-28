import MatrixComplexityLean.HigherTaylorStore
import MatrixComplexityLean.HigherScalarEquivalence

/-! # A single program for all tensor score differences -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


namespace Nonscalar

variable {U V W : Space X} {f g : Val X} {t : ℕ}

open ExactPolynomialAttention.JetCircuit

theorem score_degree_input (i : Fin n) (p : Pair n) :
    LineDegree (scoreAt (d:=d) .tensor i p) 3 :=
  LineDegree.total Finset.univ _ fun u _ =>
    ((LineDegree.coord (.inl (.inl (i,u)) : Input n d)).mul
      (LineDegree.coord (.inl (.inr (.inl (p.1,u)))))).mul
        (LineDegree.coord (.inl (.inr (.inr (p.2,u)))))

variable [NeZero n] {Ω : Set (Data (Input n d))}

theorem delta_degree (i : Fin n) (p : Pair n) : LineDegree (delta (d:=d) .tensor i p) 3 := by
  intro b z
  obtain ⟨u,hu,hf⟩ := score_degree_input i p b z
  obtain ⟨v,hv,hg⟩ := score_degree_input i (0,0) b z
  exact ⟨u-v,(Polynomial.natDegree_sub_le u v).trans (max_le hu hv),by simp [delta,hf,hg]⟩

def traceCost (n d s : ℕ) := n*d+(n*d+n*d)+(n+n) + jetCost 3*s

theorem differences (ho : IsOpen Ω) (hu : Ω.Nonempty)
    (h : EAC Ω (attention .tensor) s) :
    ∃ W, Plan (traceCost n d s) W ∧ ∀ i p, delta (n:=n) (d:=d) .tensor i p ∈ W := by
  obtain ⟨V,hv,hvo,hc,b,hb⟩ := subdomain ho hu
  obtain ⟨c,hw,_,he⟩ := h.restrict hv
  obtain ⟨P,hP⟩ := exists_source_of_standardRegularAt c.program b (he b hb).1
  have hr : ∀ x ∈ V, P.toProgram.StandardRegularAt x := by
    intro x hx; rw [hP]; exact (he x hx).1
  have hy : ∀ x ∈ V, ∀ i, P.toProgram.eval x (c.port i) = attention .tensor x i := by
    intro x hx i; rw [hP]; exact congrFun (he x hx).2 i
  obtain ⟨W,q,ht⟩ := store_program P (hr b hb)
    (show P.toProgram.arithmeticCount ≤ s by rw [hP]; exact hw)
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at q
  refine ⟨W,q,fun i p => ?_⟩
  exact (trace_stored q (hvo.mem_nhds hb) P ht
    (difference_mem hvo hc hb P hr c.port hy i p (0,0))).recover (delta_degree _ _)

end Nonscalar

end MatrixComplexity.TensorAttention
