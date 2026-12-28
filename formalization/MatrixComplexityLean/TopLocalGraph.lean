import MatrixComplexityLean.RegularCylinders
import MatrixComplexityLean.TopOrthant

/-! # Graph verification on any open patch -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open ArithmeticPath

theorem locally_finite_choice {Z H : Type} [TopologicalSpace Z] [Finite H]
    {U : Set Z} (ho : IsOpen U) (hn : U.Nonempty)
    (S : H → Set Z) (hl : ∀ i, IsLocallyClosed (S i)) (hc : ∀ u ∈ U, ∃ i, u ∈ S i) :
    ∃ i, ∃ V : Set Z, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ V ⊆ S i := by
  have he : ∃ i, (U ∩ interior (closure (S i))).Nonempty := by
    by_contra! h
    have hnd (i) : IsNowhereDense (U ∩ S i) := by
      change interior (closure _) = ∅
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      obtain ⟨y,hy,hz⟩ := (closure_inter_open_nonempty_iff
        (s := U ∩ S i) isOpen_interior).mp ⟨x,interior_subset hx,hx⟩
      exact eq_empty_iff_forall_notMem.mp (h i) y ⟨hy.1,interior_mono (closure_mono inter_subset_right) hz⟩
    have hne := IsNowhereDense.iUnion hnd
    have hi : U ⊆ ⋃ i, U ∩ S i := by
      intro x hx
      obtain ⟨i,hi⟩ := hc x hx
      exact mem_iUnion.mpr ⟨i,hx,hi⟩
    have hm := hn.mono (interior_maximal (hi.trans subset_closure) ho)
    exact hm.ne_empty hne
  obtain ⟨i,x,hx,hc⟩ := he
  obtain ⟨O,K,hO,hK,hs⟩ := hl i
  have hcl : closure (S i) ⊆ K := closure_minimal (by rw [hs]; exact inter_subset_right) hK
  obtain ⟨y,hy,hv⟩ := (closure_inter_open_nonempty_iff (s := S i)
    (ho.inter isOpen_interior)).mp ⟨x,interior_subset hc,hx,hc⟩
  rw [hs] at hy
  refine ⟨i,U ∩ interior (closure (S i)) ∩ O,(ho.inter isOpen_interior).inter hO,
    ⟨y,hv,hy.1⟩,fun _ h => h.1.1,?_⟩
  intro z hz
  rw [hs]
  exact ⟨hz.2,hcl (interior_subset hz.1.2)⟩

theorem freeze_path {Z : Type} [TopologicalSpace Z] (tree : ArithmeticDecisionTree X 0)
    (f : Z → Data X) (hf : Continuous f)
    {U : Set Z} (ho : IsOpen U) (hn : U.Nonempty)
    (hc : ∀ u ∈ U, tree.accepts .empty (f u)) :
    ∃ P ∈ tree.paths .empty [], ∃ V : Set Z, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ v ∈ V, P.realized (f v) := by
  classical
  let H := (tree.paths .empty []).toFinset
  let a : Z × Unit → Data X := f ∘ Prod.fst
  have ha : Continuous a := hf.comp continuous_fst
  let S (i : H) := {x | i.val.realized (f x)}
  have hl (i : H) : IsLocallyClosed (S i) := by
    have he : S i = (fun x => (x,())) ⁻¹' (i.val.trace a ha).realized :=
      Set.ext fun x => (i.val.mem_trace_iff a ha (x,())).symm
    rw [he]
    exact (i.val.trace a ha).locallyClosed_realized.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨i,V,hv,hne,hsub,hi⟩ := locally_finite_choice ho hn S hl (by
    intro x hx
    obtain ⟨P,hP,hr⟩ := (tree.accepts_iff_exists_path .empty (f x) []).mp
      ⟨hc x hx,by simp⟩
    exact ⟨⟨P,List.mem_toFinset.mpr hP⟩,hr⟩)
  exact ⟨i.val,List.mem_toFinset.mp i.property,V,hv,hne,hsub,fun _ h => hi h⟩

theorem local_graph_border (wilkie : Wilkie)
    (P : ArithmeticPath X) (wire : X → Triple I J L)
    (T : Tensor I J L) (x : Data (I ⊕ J))
    (hver : ∀ᶠ q : Data (I ⊕ J) × Data L in 𝓝 (x,joinedValue T x),
      P.realized (Sum.elim q.1 q.2 ∘ wire) ↔ q.2 = joinedValue T q.1) :
    Border T (6 * nonlinear P) := by
  classical
  obtain ⟨M,inst,F,o⟩ := wilkie
  let l := Fintype.card L
  let e : L ≃ Fin l := Fintype.equivFin L
  let S (t : I × (J × Fin l)) := T (t.1,t.2.1,e.symm t.2.2)
  let f : X → (I ⊕ J) ⊕ Fin l := Sum.map id e ∘ wire
  let read := fun q : Data (I ⊕ J) × Data (Fin l) => inputWithClaim q ∘ f
  have heq (u z) : read (u,z) = Sum.elim u (z ∘ e) ∘ wire := by
    funext a
    simp only [read,inputWithClaim_elim,Function.comp_apply,f]
    cases wire a <;> rfl
  have ht (u) : joinedValue S u ∘ e = joinedValue T u := by
    funext a
    simp [joinedValue,bilinearValue,S]
  have hcont : Continuous read :=
    continuous_pi fun i => (continuous_apply (f i)).comp continuous_inputWithClaim
  have hcv : Continuous (fun q : Data (I ⊕ J) × Data (Fin l) => (q.1,q.2 ∘ e)) :=
    continuous_fst.prodMk (continuous_pi fun _ => (continuous_apply _).comp continuous_snd)
  have hv : ∀ᶠ q in 𝓝 (x,joinedValue S x), P.realized (read q) ↔ q.2 = joinedValue S q.1 := by
    rw [← ht] at hver
    filter_upwards [hcv.continuousAt.preimage_mem_nhds hver] with ⟨u,z⟩ hz
    change P.realized (Sum.elim u (z ∘ e) ∘ wire) ↔ z ∘ e = joinedValue T u at hz
    rw [heq,hz,← ht]
    exact ⟨fun h => funext fun k => by simpa using congrFun h (e.symm k),
      fun h => congrArg (fun z => z ∘ e) h⟩
  have hreg := ((P.mem_trace_iff read hcont _).mpr (hv.self_of_nhds.mpr rfl)).1
  obtain ⟨W,V,hW,hx,hV,hy,hprod⟩ := mem_nhds_prod_iff'.mp
    (Filter.inter_mem ((P.isOpen_region read hcont).mem_nhds hreg) hv)
  let U := W ∩ (joinedValue S) ⁻¹' V
  have ho : IsOpen U := hW.inter (hV.preimage (joinedValue_continuous S))
  have h := (P.renameInputs f).border_of_frozen F o (Tame.Regular.cylinders F o) S ho ⟨x,hx,hy⟩
    (K := V) (by rw [rename_region]; exact fun _ hu => (hprod ⟨hu.1.1,hu.2⟩).1)
    (fun _ hu => hV.interior_eq.symm ▸ hu.2) (by
      intro u hu z hz
      rw [rename_potential,← P.trace_potential read hcont (u,z)]
      have hp := hprod (show (u,z) ∈ W ×ˢ V from ⟨hu.1,hz⟩)
      rw [AcceptingTrace.potential_eq_zero_iff _ hp.1,P.mem_trace_iff]
      exact hp.2)
  have hb := border_pull_output h e
  simpa only [Border,nonlinear,S,Equiv.symm_apply_apply,ArithmeticPath.renameInputs,
    Program.nonlinearCount_renameInputs] using hb

theorem graph_verification (wilkie : Wilkie)
    (T : Tensor I J L) (tree : ArithmeticDecisionTree (Triple I J L) 0)
    (D : Set (Data (Triple I J L))) (hd : Patch T D)
    (hc : ∀ u z, Sum.elim u z ∈ D →
      (tree.accepts .empty (Sum.elim u z) ↔ z = joinedValue T u)) :
    ∃ P ∈ tree.paths .empty [], ∃ x ∈ D, P.realized x ∧ Border T (6 * nonlinear P) := by
  obtain ⟨P,hP,U,hU,hn,hu,hf⟩ := freeze_path tree _
    (read_continuous.comp (continuous_id.prodMk (joinedValue_continuous T)))
    (patch_open T hd) hd.2 (fun u h => (hc _ _ h).mpr rfl)
  obtain ⟨x,hx⟩ := hn
  refine ⟨P,hP,_,hu hx,hf x hx,local_graph_border wilkie P id T x ?_⟩
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hU.mem_nhds hx),
    read_continuous.continuousAt.preimage_mem_nhds (hd.1.mem_nhds (hu hx))] with ⟨u,z⟩ ha hb
  change P.realized (Sum.elim u z) ↔ z = joinedValue T u
  constructor
  · intro h
    apply (hc _ _ hb).mp
    exact ((tree.accepts_iff_exists_path _ _ []).mpr ⟨P,hP,h⟩).1
  · rintro rfl
    exact hf _ ha

end MatrixComplexity.BatchedTop1
