import MatrixComplexityLean.HigherCounts
import MatrixComplexityLean.WeightedProductWork

/-! # Three rectangular products and one exponential per nonreference generator -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open ArithmeticFormula

theorem gen_product {X : Type} [Fintype X] {n p d N : ℕ}
    (hn : n ≤ N) (hp : p ≤ N) (op : Operation)
    (a b : Row n d → X) (c f : Row p d → X) :
    DF (fun (x : Data X) (q : Row n p) => ∑ u : Fin d,
      op.value (x (a (q.1,u))) (x (b (q.1,u))) * (x (c (q.2,u)) - x (f (q.2,u))))
      (2*N*d + rectWork N d N) := by
  have hw := ((df_op op a b).pair (df_op .sub c f)).view
    (Sum.elim Sum.inl (Sum.inr ∘ Prod.swap) : ProductIn (Fin n) (Fin d) (Fin p) → _)
  have h := hw.thenDo ((rectWork_spec N d N).get (by simpa) (by simp) (by simpa))
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  exact h.mono (Nat.add_le_add_right (by nlinarith) _)

theorem gen_work (m d : ℕ) :
    DF (fun (x : Data (Input (m+1) d)) (p : Gens m) => gen p x)
      (3*(2*(m+1)*d + rectWork (m+1) d (m+1))) := by
  have ha : DF (fun (x : Data (Input (m+1) d)) (p : Side m) => ga p x)
      (2*(m+1)*d + rectWork (m+1) d (m+1)) :=
    gen_product (X:=Input (m+1) d) (d:=d) le_rfl (Nat.le_succ m) .add
      (fun p => .inl (.inl p)) (fun p => .inl (.inr (.inr (0,p.2))))
      (fun p => .inl (.inr (.inl (p.1.succ,p.2)))) (fun p => .inl (.inr (.inl (0,p.2))))
  have hb : DF (fun (x : Data (Input (m+1) d)) (p : Pair m) => gb p x)
      (2*(m+1)*d + rectWork (m+1) d (m+1)) :=
    gen_product (X:=Input (m+1) d) (d:=d) (Nat.le_succ m) (Nat.le_succ m) .sub
      (fun p => .inl (.inr (.inl (p.1.succ,p.2)))) (fun p => .inl (.inr (.inl (0,p.2))))
      (fun p => .inl (.inr (.inr (p.1.succ,p.2)))) (fun p => .inl (.inr (.inr (0,p.2))))
  have hc : DF (fun (x : Data (Input (m+1) d)) (p : Side m) => gc p x)
      (2*(m+1)*d + rectWork (m+1) d (m+1)) :=
    gen_product (X:=Input (m+1) d) (d:=d) le_rfl (Nat.le_succ m) .add
      (fun p => .inl (.inl p)) (fun p => .inl (.inr (.inl (0,p.2))))
      (fun p => .inl (.inr (.inr (p.1.succ,p.2)))) (fun p => .inl (.inr (.inr (0,p.2))))
  apply ((ha.pair (hb.pair hc)).mono (by omega : _ ≤ 3*(2*(m+1)*d + rectWork (m+1) d (m+1)))).congr
  rintro x (p|p|p) <;> rfl

def edgeWork (n d : ℕ) := 3*(2*n*d + rectWork n d n) + need .strassen n

theorem gen_exp (m d : ℕ) :
    Budget univ (fun (x : Data (Input (m+1) d)) (p : Gens m) => Real.exp (gen p x))
      (edgeWork (m+1) d) (need .strassen (m+1)) := by
  have h := (Budget.of_df (gen_work m d) univ).thenDo (Budget.exps univ (id : Gens m → Gens m))
  rw [gen_card,zero_add] at h
  exact h

end MatrixComplexity.TensorAttention
