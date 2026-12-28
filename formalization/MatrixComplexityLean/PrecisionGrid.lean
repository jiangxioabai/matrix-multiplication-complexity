import MatrixComplexityLean.PrecisionCrossing

/-! # Counting bad derivatives in the product grid by coordinate exchange -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


namespace Oscillation

variable {L L' : List Fn} {f g : Fn} {U : Set ℝ}

variable [Fintype X] [DecidableEq X] {x : Data X} {F G : Data X → ℝ} {V : Set (Data X)}
abbrev Nodes (X : Type) (r : ℕ) := X → Fin (r+1)

def swap (q : X) : Nodes X r × Fin (r+1) ≃ Nodes X r × Fin (r+1) where
  toFun p := (Function.update p.1 q p.2,p.1 q)
  invFun p := (Function.update p.1 q p.2,p.1 q)
  left_inv p := by simp
  right_inv p := by simp

theorem fiber_sum (q : X) (f : Nodes X r → ℝ) (a : ℝ) :
    (∑ z : Nodes X r, (bad (fun j => f (Function.update z q j)) a).card) =
      (bad f a).card * (r+1) := by
  let v (z : Nodes X r) := if a < |f z| then 1 else 0
  have he := (swap (r:=r) q).sum_comp (fun p => v p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simp only [bad,Finset.card_filter]
  simp only [swap,v,Equiv.coe_fn_mk,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,nsmul_eq_mul,← Finset.mul_sum] at he
  rw [mul_comm]
  exact he

def node (x : Data X) (η : ℝ) (z : Nodes X r) : Data X := fun i => x i + grid η (z i)

theorem node_in (he : 0 < η) (z : Nodes X r) :
    node x η z ∈ Metric.ball x (endPoint r η) := by
  rw [Metric.mem_ball,dist_pi_lt_iff (by unfold endPoint; positivity)]
  intro i
  simpa [Real.dist_eq,node,abs_of_pos (grid_in he (z i)).1] using! (grid_in he (z i)).2

def base (x : Data X) (η : ℝ) (z : Nodes X r) (q : X) :=
  Function.update (node x η z) q (x q)

theorem line_in (he : 0 < η) (z : Nodes X r) (q : X) {t : ℝ}
    (ht : t ∈ Ioo 0 (endPoint r η)) : axis (base x η z q) q t ∈ Metric.ball x (endPoint r η) := by
  rw [Metric.mem_ball,dist_pi_lt_iff (by unfold endPoint; positivity)]
  intro i
  by_cases hi : i = q
  · subst i
    simpa [Real.dist_eq,axis,base,abs_of_pos ht.1] using! ht.2
  · simpa [Real.dist_eq,axis,base,node,hi,Pi.single_eq_of_ne hi,
      abs_of_pos (grid_in he (z i)).1] using! (grid_in he (z i)).2

theorem line_node (x : Data X) (η : ℝ) (z : Nodes X r) (q : X) (j : Fin (r+1)) :
    axis (base x η z q) q (grid η j) = node x η (Function.update z q j) := by
  funext i
  by_cases hi : i = q
  · subst i; simp [axis,base,node]
  · simp [axis,base,node,hi,Pi.single_eq_of_ne hi]

def Partial (V : Set (Data X)) (F G : Data X → ℝ) (q : X) :=
  ∀ x ∈ V, HasDerivAt (fun t => F (axis x q t)) (G x) 0

theorem Partial.line {q : X} (h : Partial V F G q) {t : ℝ} (ht : axis x q t ∈ V) :
    HasDerivAt (fun s => F (axis x q s)) (G (axis x q t)) t := by
  have hd := h _ ht
  rw [← sub_self t] at hd
  have h' := hd.comp (h:=fun s => s-t) t ((hasDerivAt_id' t).sub_const t)
  have he : (fun s => F (axis (axis x q t) q s)) ∘ (fun s => s-t) =
      fun s => F (axis x q s) := by
    funext s
    apply congrArg F
    funext i
    simp only [axis]
    ring
  rwa [he,mul_one] at h'

def count (x : Data X) (r : ℕ) (η ε : ℝ) (F : Data X → ℝ) :=
  (bad (fun z : Nodes X r => F (node x η z)) ε).card

theorem count_step (kh : Khovanskii) {q : X} (he : 0 < η) (ha : 0 < ε)
    (hb : Metric.ball x (endPoint r η) ⊆ V) (hp : Partial V F G q)
    (hc : EAC V (fun y (_ : Unit) => G y) s) :
    count x r η (4*ε/η) G * (r+1) ≤
      2*(count x r η ε F * (r+1)) + Fintype.card (Nodes X r) * (crossings s+1) := by
  unfold count
  rw [← fiber_sum q,← fiber_sum q]
  simp only [← line_node]
  rw [Finset.mul_sum]
  have hsum : Fintype.card (Nodes X r) * (crossings s+1) =
      ∑ _ : Nodes X r, (crossings s+1) := by simp
  rw [hsum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have ht (t) (h : t ∈ Ioo 0 (endPoint r η)) : axis (base x η z q) q t ∈ V :=
    hb (line_in he z q h)
  obtain ⟨u,hu,hu',hS⟩ := levels kh hc (base x η z q) (Pi.single q 1)
    (by unfold endPoint; positivity : 0 < endPoint r η) (by positivity : 0 < 2*ε/η) ht
  rw [← add_assoc]
  exact line_exception (f:=fun t => F (axis (base x η z q) q t))
    (g:=fun t => G (axis (base x η z q) q t)) he ha
    (fun t h => hp.line (ht t h)) hu hu' hS

end Oscillation

end MatrixComplexity.AttentionPrecision
