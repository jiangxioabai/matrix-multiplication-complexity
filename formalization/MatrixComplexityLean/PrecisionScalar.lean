import MatrixComplexityLean.PrecisionPartials
import MatrixComplexityLean.PrecisionImage

/-! # Summing the approximate circuit and compiling an exact scalar reference -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


open Hessian Oscillation
namespace Mixed


variable {V : Set (Data (Inputs (m+1) d))}

theorem scalar {f : Data X → Data (Fin (m+1))} {U : Set (Data X)}
    (hc : EAC U f s) : EAC U (fun x (_ : Unit) => ∑ i, f x i) (s+m) := by
  obtain ⟨c,hc,_,he⟩ := hc
  let C : Code X Unit := (compileAttentionRowSum c id).view (fun _ => none)
  refine ⟨C,?_,by simp,?_⟩
  · exact (compileAttentionRowSum_spec c id 0).2.1.le.trans (Nat.add_le_add_right hc m)
  · intro x hx
    have h := compileAttentionRowSum_spec c id x
    refine ⟨h.2.2.mpr (he x hx).1,funext fun _ => h.1.trans ?_⟩
    simp [(he x hx).2]

def reference (n d : ℕ) := n*n*(d*2)+4*n*n+n+n

theorem total_work : EAC univ (fun (x : Data (Inputs (m+1) d)) (_ : Unit) => total x)
    (reference (m+1) d) := by
  have h := df_dot (fun (q : Pair (m+1)) (a : Fin d) => qPort q.1 a)
    (fun q a => kPort q.2 a)
  have he := scalar (readout (h.asEAC univ))
  simp only [Fintype.card_prod,Fintype.card_fin] at he
  exact he.mono (by unfold reference; omega)

theorem scalar_approx (ha : Approximates V ε s) :
    ∃ (l : ℕ) (P : Program (Inputs (m+1) d) l) (o : Fin l), P.arithmeticCount ≤ s+m ∧
      ∀ x ∈ V, P.StandardRegularAt x ∧ |P.eval x o - total x| ≤ ((m:ℝ)+1)*ε := by
  obtain ⟨f,hc,he⟩ := ha
  obtain ⟨C,hc',_,hf⟩ := scalar hc
  refine ⟨_,C.program,C.port (),hc',fun x hx => ⟨(hf x hx).1,?_⟩⟩
  change |C.value x () - total x| ≤ _
  rw [(hf _ hx).2,total,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he x hx i)).trans (by simp)

theorem error_work {P : Program (Inputs (m+1) d) l} {o : Fin l}
    (hp : P.arithmeticCount ≤ s) (hr : ∀ x ∈ V, P.StandardRegularAt x) :
    EAC V (fun x (_ : Unit) => P.eval x o - total x) (s + reference (m+1) d + 1) := by
  have h : EAC V (fun x (_ : Unit) => P.eval x o) s :=
    ⟨⟨l,P,fun _ => o⟩,hp,by simp,fun x hx => ⟨hr x hx,rfl⟩⟩
  have he := (h.pair (total_work.restrict (subset_univ V))).thenDo
    ((df_op .sub (Sum.inl : Unit → Unit ⊕ Unit) Sum.inr).asEAC univ)
  exact he.mono (by simp)

theorem analytic_mixed (i j : Fin (m+1)) (a b : Fin d) (x : Data (Inputs (m+1) d)) :
    AnalyticAt ℝ (fun y => mixed y i a j b) x := by
  have h1 : Partial univ total (fun y => grad y i a) (qPort i a) := fun y _ => q_grad y i a
  have h2 : Partial univ (fun y => grad y i a) (fun y => mixed y i a j b) (kPort j b) :=
    fun y _ => k_mixed y i a j b
  obtain ⟨C,_,_,he⟩ := h2.work univ_nonempty isOpen_univ
    (h1.work univ_nonempty isOpen_univ total_work)
  have h : (fun y => mixed y i a j b) = fun y => C.program.eval y (C.port ()) :=
    funext fun y => (congrFun (he y trivial).2 ()).symm
  rw [h]
  exact C.program.analyticAt_eval x (he x trivial).1 _

end Mixed

end MatrixComplexity.AttentionPrecision
