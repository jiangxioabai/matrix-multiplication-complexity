import MatrixComplexityLean.TopBarrierLimit
import MatrixComplexityLean.TopLocalGraph
import MatrixComplexityLean.VerificationPathAnalyticity
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Open path sets with fixed numerical readouts -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


def SheetCore (P : ArithmeticPath X) (o : Y → Return P.registers) (v : Data Y) :=
  {x | P.realized x ∧ ∀ i, returned P x (o i) = v i}

def Sheet (P : ArithmeticPath X) (o : Y → Return P.registers) (v : Data Y) :=
  interior (SheetCore P o v)

theorem safe_open (P : ArithmeticPath X) : IsOpen {x | Safe P x} := by
  let f : Data X × Unit → Data X := Prod.fst
  exact (P.isOpen_region f continuous_fst).preimage (continuous_id.prodMk (continuous_const (y := ())))

theorem realized_safe {P : ArithmeticPath X} {x : Data X} (h : P.realized x) : Safe P x := by
  refine ⟨h.1,?_⟩
  rintro ⟨a,b,s⟩ ht
  have hh := h.2 _ ht
  cases s
  · exact hh
  · trivial
  · exact hh

theorem sheet_safe {P : ArithmeticPath X} {x : Data X} {o : Y → Return P.registers}
    {v : Data Y} (h : x ∈ Sheet P o v) : Safe P x :=
  realized_safe (show x ∈ SheetCore P o v from interior_subset h).1

theorem sheet_core (P : ArithmeticPath X) (o : Y → Return P.registers) (v : Data Y)
    (x : Data X) (hx : Safe P x)
    (he : ∀ (f : Data X → ℝ) (c : ℝ), AnalyticAt ℝ f x →
      (∀ y ∈ SheetCore P o v, f y = c) → f x = c) :
    x ∈ SheetCore P o v := by
  have ha := P.program.analyticAt_eval x hx.1
  constructor
  · refine ⟨hx.1,?_⟩
    rintro ⟨a,b,s⟩ ht
    have hh := hx.2 _ ht
    cases s
    · exact hh
    · exact he _ _ ((ha a).sub (ha b)) (fun _ hy => hy.1.2 _ ht)
    · exact hh
  · intro i
    apply he (fun y => returned P y (o i)) (v i) _ (fun _ hy => hy.2 i)
    cases o i
    · exact analyticAt_const
    · exact ha _

theorem core_on_closure (P : ArithmeticPath X) (o : Y → Return P.registers) (v : Data Y)
    {x : Data X} (hs : Safe P x) (h : x ∈ closure (SheetCore P o v)) :
    x ∈ SheetCore P o v := by
  apply sheet_core P o v x hs
  intro f c ha he
  by_contra hn
  obtain ⟨y,hy,hne⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
    (ha.continuousAt.eventually_ne hn)).exists
  exact hne (he y hy)

theorem sheet_on_closure (P : ArithmeticPath X) (o : Y → Return P.registers) (v : Data Y)
    {x : Data X} (hs : Safe P x) (h : x ∈ closure (Sheet P o v)) :
    x ∈ Sheet P o v := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ((safe_open P).mem_nhds hs)
  let B := Metric.ball x r
  obtain ⟨y,hy,hyB⟩ := (closure_inter_open_nonempty_iff Metric.isOpen_ball).mp
    (show (closure (Sheet P o v) ∩ B).Nonempty from ⟨x,h,Metric.mem_ball_self hr⟩)
  have uniq (f : Data X → ℝ) (c : ℝ) (ha : AnalyticOnNhd ℝ f B)
      (he : ∀ z ∈ SheetCore P o v, f z = c) : ∀ z ∈ B, f z = c := by
    have hh : f =ᶠ[𝓝 y] fun _ => c := Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp hy :
      ∀ᶠ z in 𝓝 y, z ∈ SheetCore P o v) he
    have hc : AnalyticOnNhd ℝ (fun _ : Data X => c) B := fun _ _ => analyticAt_const
    exact fun _ hz => ha.eqOn_of_preconnected_of_eventuallyEq hc
      (convex_ball x r).isPreconnected hyB hh hz
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (Metric.ball_mem_nhds x hr)
  intro z hz
  have hreg := (hb hz).1
  refine ⟨⟨hreg,?_⟩,?_⟩
  · rintro ⟨a,b,s⟩ ht
    have hh := (hb hz).2 _ ht
    cases s
    · exact hh
    · exact uniq (fun q => P.program.eval q a - P.program.eval q b) 0
        (fun q hq => (P.program.analyticAt_eval q (hb hq).1 a).sub
          (P.program.analyticAt_eval q (hb hq).1 b)) (fun _ hq => hq.1.2 _ ht) z hz
    · exact hh
  · intro i
    apply uniq (fun q => returned P q (o i)) (v i) _ (fun _ hq => hq.2 i) z hz
    intro q hq
    cases o i
    · exact analyticAt_const
    · exact P.program.analyticAt_eval q (hb hq).1 _

theorem open_sheet [Fintype Y] {D : Set (Data X)} (hd : Dense D) {s : ℕ}
    {tree : ArithmeticDecisionTree X 0} {F : Data X → Data Y} (hs : Solves tree D F)
    (hf : FiniteOutput F) (hw : Within tree D ArithmeticPath.work s)
    {U : Set (Data X)} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ P ∈ tree.paths .empty [], P.work ≤ s ∧
      ∃ (o : Y → Return P.registers) (v : Data Y) (x : Data X),
        x ∈ U ∧ x ∈ Sheet P o v ∧ x ∈ D ∧ ∀ y ∈ Sheet P o v, y ∈ D → F y = v := by
  classical
  obtain ⟨C,hC⟩ := hf
  let H := (tree.paths .empty []).toFinset.filter (fun P => P.work ≤ s)
  have path (a : H) := (Finset.mem_filter.mp a.property).1
  choose out hout using (fun a : H => hs.2 _ (List.mem_toFinset.mp (path a)))
  let Z := (↥H) × (Y → ↥C)
  let v (i : Z) := fun j => (i.2 j).val
  let E (i : Z) := D ∩ SheetCore i.1.val (out i.1) (v i)
  have hsub : D ⊆ ⋃ i, E i := by
    intro x hx
    obtain ⟨P,hP,hpx⟩ := hs.path hx
    let a : H := ⟨P,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hP,hw _ hP _ hx hpx⟩⟩
    exact mem_iUnion.mpr ⟨(a,fun j => ⟨F x j,hC x j⟩),hx,hpx,hout a x hx hpx⟩
  have hc : ∀ x ∈ U, ∃ i, x ∈ closure (E i) := by
    intro x _
    exact mem_iUnion.mp (closure_minimal (hsub.trans (iUnion_mono fun _ => subset_closure))
      (isClosed_iUnion_of_finite fun _ => isClosed_closure) (hd x))
  obtain ⟨i,V,hV,⟨y,hy⟩,hvu,hve⟩ := locally_finite_choice ho hne _ (fun _ =>
    isClosed_closure.isLocallyClosed) hc
  obtain ⟨x,hx,hxv⟩ := (closure_inter_open_nonempty_iff hV).mp
    (show (closure (E i) ∩ V).Nonempty from ⟨y,hve hy,hy⟩)
  refine ⟨_,List.mem_toFinset.mp (path i.1),(Finset.mem_filter.mp i.1.property).2,
    out i.1,v i,x,hvu hxv,?_,hx.1,?_⟩
  · apply mem_interior_iff_mem_nhds.mpr
    apply mem_of_superset (inter_mem (hV.mem_nhds hxv)
      ((safe_open _).mem_nhds (realized_safe hx.2.1)))
    intro z hz
    exact core_on_closure _ _ _ hz.2 (closure_mono inter_subset_right (hve hz.1))
  · intro z hz hzD
    have hj : z ∈ SheetCore i.1.val (out i.1) (v i) := interior_subset hz
    exact funext fun j => (hout i.1 _ hzD hj.1 j).symm.trans (hj.2 j)

end MatrixComplexity.BatchedTop1
