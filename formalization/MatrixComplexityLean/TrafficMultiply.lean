import MatrixComplexityLean.TrafficSubstitute
import MatrixComplexityLean.ClippingPadding
import MatrixComplexityLean.TrafficProducts

/-! # Correctness on the padded input and output arrays -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

open PerExampleGradientClipping (pad pad_at pad_product pad_wire wire wire_read wire_const)
variable {q : Task X O} {A : Set (Scalar X)}

abbrev Padded (X : Type) (h v u : ℕ) := Data X → Matrix (Rows v h) (Rows u h) ℝ

def sourceL (P : Padded X h v u) (w : ℕ) : Seed X (Raw u v w) h :=
  fun x => Sum.elim (fun ij k => P x (ij.2,k.2) (ij.1,k.1)) (fun _ _ => 0)
def sourceR (P : Padded X h v w) (u : ℕ) : Seed X (Raw u v w) h :=
  fun x => Sum.elim (fun _ _ => 0) (fun ij k => P x (ij.1,k.1) (ij.2,k.2))

theorem jet_product (L : Padded X h v u) (R : Padded X h v w)
    (P : Program (Raw u v w) n) (hp : P.DivisionFree) (x : Data X)
    (i : Rows u h) (j : Rows w h) (a : Fin n)
    (he : ∀ z, P.eval z a = matrixMap (Fin u) (Fin v) (Fin w) z (i.1,j.1)) :
    mixedLane (rowJet (sourceL L w) (sourceR R u) P a) (i.2,j.2) x = ((L x)ᵀ * R x) i j := by
  rw [mixedLane,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply mixed_identity (P.evalJet_realizes 0 (sourceL L w x) (sourceR R u x) (i.2,k) (k,j.2)
    (P.hasDerivativeDataAt_of_standardRegularAt 0 (P.standardRegularAt_of_divisionFree hp 0)) a)
  intro s t
  rw [he,matrixMap,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [sourceL,sourceR]
  <;> ring

theorem wire_available {f : Scalar X} (h : wire f) : Available (range coord) f := by
  obtain ⟨i,h⟩ := h
  cases i with
  | inl i => exact Or.inl ⟨i,(funext h).symm⟩
  | inr c => exact Or.inr ⟨c,funext h⟩

theorem blocked [Fintype J] {L : Data X → Matrix J I ℝ} {R : Data X → Matrix J K ℝ}
    (hl : ∀ j i, wire (fun x => L x j i)) (hr : ∀ j k, wire (fun x => R x j k))
    (e : J ↪ Rows v h) (a : I ↪ Rows u h) (b : K ↪ Rows w h) (hm : blockMemory h ≤ q.mem) :
    Job q (range coord) (ports fun x (p : I × K) => ∑ j, L x j p.1 * R x j p.2)
      (rectWork u v w * blockTransfers h) := by
  let F : Padded X h v u := fun x => pad e a (L x)
  let G : Padded X h v w := fun x => pad e b (R x)
  have hx : Feeds (range coord) (sourceL F w) := by
    rintro (i|i) k
    · exact wire_available (pad_wire e a hl _ _)
    · exact wire_available (wire_const _)
  have hy : Feeds (range coord) (sourceR G u) := by
    rintro (i|i) k
    · exact wire_available (wire_const _)
    · exact wire_available (pad_wire e b hr _ _)
  obtain ⟨c,hc,hd,he⟩ := (rectWork_spec u v w).get (I:=Fin u) (J:=Fin v) (K:=Fin w)
    (by simp) (by simp) (by simp)
  apply (jet_job hm hx hy c.program (hd rfl)).relax Subset.rfl _ (Nat.mul_le_mul_right _ hc)
  rintro f ⟨⟨i,k⟩,rfl⟩
  let j := c.port ((a i).1,(b k).1)
  apply mem_iUnion.mpr
  refine ⟨j,Sum.inr (Sum.inr ((a i).2,(b k).2)),?_⟩
  funext x
  have ht := jet_product F G c.program (hd rfl) x (a i) (b k) j
    (fun z => congrFun (he z (mem_univ _)).2 _)
  unfold F G at ht
  rw [pad_product,pad_at] at ht
  exact ht

theorem packing (hn : n ≤ u*h) : Nonempty (Fin n ↪ Rows u h) :=
  Function.Embedding.nonempty_of_card_le (by simpa [Rows])

theorem packed_mm (hn : n ≤ u*h) (hd : d ≤ v*h) (hm : blockMemory h ≤ M) :
    ComputesIO (mm n d n M) (rectWork u v u * blockTransfers h + n*n*2) := by
  obtain ⟨a⟩ := packing hn
  obtain ⟨e⟩ := packing hd
  have he : Fintype.card (Rows n n) = n*n := by simp [Rows]
  rw [← he]
  apply Job.finish (by change 0 < M; unfold blockMemory at hm; omega)
  exact blocked (L:=fun x j i => x (Sum.inl (i,j))) (R:=fun x j k => x (Sum.inr (j,k)))
    (fun _ _ => wire_read _) (fun _ _ => wire_read _) e a a hm

theorem scalar_mm (hm : AdmissibleMemory M) :
    ComputesIO (mm n d n M) (rectWork n d n * 3 + n*n*2) := by
  have he : Fintype.card (Rows n n) = n*n := by simp [Rows]
  rw [← he]
  apply Job.finish (show 0 < M from lt_of_lt_of_le (by decide : 0 < 2) hm)
  exact spill_circuit hm id (((rectWork_spec n d n).get (I:=Fin n) (J:=Fin d) (K:=Fin n)
    (by simp) (by simp) (by simp)).asEAC univ)

end MatrixComplexity.Communication
