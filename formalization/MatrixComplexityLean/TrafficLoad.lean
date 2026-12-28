import MatrixComplexityLean.TrafficLocal

/-! # Loading finite sets and spilling a family of local expressions -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {q : Task X O} {S R W : State X O}

variable {A B C D E : Set (Scalar X)} {f g u : Scalar X}

theorem loading (S : State X O) (hA : Small A s) (ha : Ready S A) (hm : s ≤ q.mem) :
    ∃ R k, k ≤ s ∧ Run q S R k ∧ R.fast = A := by
  obtain ⟨B,hB,hb⟩ := hA
  let C := B.filter (· ∈ A)
  have hc : C.card ≤ s := (Finset.card_filter_le _ _).trans hb
  have he : (↑C : Set (Scalar X)) = A := Set.ext fun f =>
    ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨hB h,h⟩⟩
  suffices ∀ D : Finset (Scalar X), ↑D ⊆ A → D.card ≤ s →
      ∃ R k, k ≤ D.card ∧ Run q S R k ∧ R.fast = ↑D by
    obtain ⟨R,k,hk,hr,he'⟩ := this C he.le hc
    exact ⟨R,k,hk.trans hc,hr,he'.trans he⟩
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _ _
    exact ⟨_,0,le_rfl,Run.snoc .nil (.drop (empty_subset _)),by simp [State.keep]⟩
  | @insert f D hf ih =>
    simp only [Finset.coe_insert,Finset.card_insert_of_notMem hf,insert_subset_iff]
    rintro ⟨ha',hD⟩ hh
    obtain ⟨R,k,hk,hr,he'⟩ := ih hD (by omega)
    have hs : Small (insert f R.fast) q.mem :=
      (show Small R.fast D.card from ⟨D,he'.le,le_rfl⟩).insert f |>.mono Subset.rfl (by omega)
    rcases (ha.extend hr) _ ha' with h|⟨a,h⟩
    · exact ⟨_,_,Nat.succ_le_succ hk,hr.snoc (.read h Subset.rfl hs),by simp [State.keep,he']⟩
    · exact ⟨_,_,by omega,hr.snoc (.gate (.copy (Or.inr ⟨_,h⟩)) Subset.rfl hs),
        by simp [State.record,he']⟩

theorem spill (h : f ∈ S.fast) :
    ∃ R, Run q S R 1 ∧ R.fast = S.fast ∧ f ∈ R.slow :=
  ⟨_,Run.snoc .nil (.store h (Small.empty 1) (fun _ hx => False.elim hx)),rfl,Or.inl rfl⟩

theorem Job.batch [Fintype I] (hA : Small A s)
    (hm : s+m ≤ q.mem) {p : I → Scalar X} (h : ∀ i, Local q A m (p i)) :
    Job q A (range p) (s+Fintype.card I) := by
  intro S hS
  obtain ⟨R,k,hk,hr,he⟩ := loading S hA hS (q:=q) (by omega)
  have he' (D : Finset I) : ∃ W, Run q R W D.card ∧ W.fast = A ∧ Ready W (p '' (↑D : Set I)) := by
    induction D using Finset.induction_on with
    | empty => exact ⟨R,.nil,he,by simp [Ready]⟩
    | @insert i D hi ih =>
      obtain ⟨W,hw,hh,ha⟩ := ih
      obtain ⟨Y,hy,hf⟩ := h i W s hh.ge (hh.symm ▸ hA) hm
      obtain ⟨Z,hz,hk,hp⟩ := spill (q:=q) (S:=Y) (f:=p i) (by rw [hf];simp)
      have hd : A ⊆ Z.fast := by rw [hk,hf,hh]; exact subset_insert _ _
      have ht : Run q W (Z.keep A) 1 := (hy.trans hz).snoc (.drop hd)
      rw [Finset.card_insert_of_notMem hi,Finset.coe_insert,image_insert_eq]
      refine ⟨_,hw.trans ht,rfl,?_⟩
      rintro f (rfl|hf)
      · exact Or.inl hp
      exact ha.extend ht _ hf
  obtain ⟨W,hw,_,hh⟩ := he' Finset.univ
  exact ⟨_,_,Nat.add_le_add hk le_rfl,hr.trans hw,by simpa using hh⟩

theorem Job.gate (ha : Small A 2) (hm : AdmissibleMemory q.mem)
    (h : GateOp q.domain A f) : Job q A {f} 3 := by
  intro S hS
  obtain ⟨R,k,hk,hr,he⟩ := loading S ha hS hm
  have hg : GateOp q.domain R.fast f := by rw [he];exact h
  have ha' : Small ({f} : Set (Scalar X)) q.mem :=
    ⟨{f},by simp,by simp; unfold AdmissibleMemory at hm; omega⟩
  have hh := hr.snoc (.gate hg (singleton_subset_iff.mpr (mem_insert _ _)) ha')
  obtain ⟨Y,hy,_,hf⟩ := spill (q:=q) (S:=R.record f {f}) (f:=f) (mem_singleton _)
  exact ⟨Y,_,by omega,hh.trans hy,by simpa [Ready] using (show Available Y.slow f from Or.inl hf)⟩

def ports (b : Data X → Data I) : Set (Scalar X) := range (fun i x => b x i)

theorem Job.finish [Fintype O] (hm : 0 < q.mem) (h : Job q (range coord) (ports q.result) t) :
    ComputesIO q (t+Fintype.card O*2) := by
  obtain ⟨S,k,hk,hr,ha⟩ := h _ ready_initial
  have he (D : Finset O) : ∃ R m, m ≤ D.card*2 ∧ Run q S R m ∧ ↑D ⊆ R.done := by
    induction D using Finset.induction_on with
    | empty => exact ⟨S,0,by simp,.nil,by simp⟩
    | @insert i D hi ih =>
      obtain ⟨R,m,hm',hw,hd⟩ := ih
      let f := fun x => q.result x i
      have hf : Small ({f} : Set (Scalar X)) 1 := ⟨{f},by simp,by simp⟩
      obtain ⟨W,l,hl,hy,hf'⟩ := loading R hf ((ha.extend hw).lower
        (singleton_subset_iff.mpr (mem_range_self i))) hm
      have hg : Move q W (W.write f {i}) 1 :=
        .store (by simp [hf']) ⟨{i},by simp,by simp⟩ (by rintro j rfl x _;rfl)
      rw [Finset.card_insert_of_notMem hi,Finset.coe_insert]
      refine ⟨_,_,by omega,(hw.trans hy).snoc hg,?_⟩
      exact insert_subset (Or.inr rfl) ((hd.trans hy.retained.2).trans subset_union_left)
  obtain ⟨R,m,hm',hw,hd⟩ := he Finset.univ
  rw [Finset.coe_univ] at hd
  exact ⟨_,_,hr.trans hw,univ_subset_iff.mp hd,Nat.add_le_add hk hm'⟩

end MatrixComplexity.Communication
