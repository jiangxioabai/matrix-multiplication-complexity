import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Freezing an accepting sign trace

A signed trace has an open region where strict tests and gate domain
conditions hold. The remaining equality tests are relatively closed there.
Finitely many such traces covering a continuous graph yield one trace that
defines the graph on a product neighborhood with compact output fiber.
-/

namespace MatrixComplexity.MatrixProductVerification

open Set
open scoped Topology

private theorem nowhereDense_of_locallyClosed_of_empty_interior
    {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsLocallyClosed S) (he : interior S = ∅) : IsNowhereDense S := by
  obtain ⟨O, F, hO, hF, hr⟩ := hS
  have hcl : closure S ⊆ F := closure_minimal (by rw [hr]; exact inter_subset_right) hF
  change interior (closure S) = ∅
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨y, hy, hyint⟩ :=
    (closure_inter_open_nonempty_iff (s := S) isOpen_interior).mp
      ⟨x, interior_subset hx, hx⟩
  have hsubset : interior (closure S) ⊆ F := interior_subset.trans hcl
  have hsub : O ∩ interior (closure S) ⊆ S := by
    intro z hz
    exact hr.symm ▸ (show z ∈ O ∩ F from ⟨hz.1, hsubset hz.2⟩)
  have hyO : y ∈ O := by
    rw [hr] at hy
    exact hy.1
  have hmem : y ∈ interior S :=
    interior_maximal hsub (hO.inter isOpen_interior) ⟨hyO, hyint⟩
  rw [he] at hmem
  exact hmem

private theorem some_trace_has_interior {I X : Type*} [Finite I] [Nonempty X]
    [TopologicalSpace X] (S : I → Set X) (hS : ∀ i, IsLocallyClosed (S i))
    (hcover : ⋃ i, S i = univ) : ∃ i, (interior (S i)).Nonempty := by
  by_contra h
  have hnd : IsNowhereDense (⋃ i, S i) := IsNowhereDense.iUnion fun i =>
    nowhereDense_of_locallyClosed_of_empty_interior (hS i)
      (Set.not_nonempty_iff_eq_empty.mp (fun hi => h ⟨i, hi⟩))
  simp [hcover, IsNowhereDense] at hnd

/-- Arithmetic gate domains and strict comparison signs are included in
`region`. The `residual` list records the equality tests. -/
structure AcceptingTrace (X Z : Type*) [TopologicalSpace X] [TopologicalSpace Z] where
  region : Set (X × Z)
  region_open : IsOpen region
  equalities : ℕ
  residual : Fin equalities → X × Z → ℝ
  residual_continuous : ∀ i, ContinuousOn (residual i) region

namespace AcceptingTrace

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

def realized (trace : AcceptingTrace X Z) : Set (X × Z) :=
  {q ∈ trace.region | ∀ i, trace.residual i q = 0}

@[simp] theorem mem_realized (trace : AcceptingTrace X Z) (q : X × Z) :
    q ∈ trace.realized ↔ q ∈ trace.region ∧ ∀ i, trace.residual i q = 0 :=
  Iff.rfl

theorem locallyClosed_realized (trace : AcceptingTrace X Z) : IsLocallyClosed trace.realized := by
  classical
  choose F hF htrace using fun i =>
    continuousOn_iff_isClosed.mp (trace.residual_continuous i) ({0} : Set ℝ) isClosed_singleton
  refine ⟨trace.region, ⋂ i, F i, trace.region_open, isClosed_iInter hF, ?_⟩
  ext q
  simp only [mem_realized, mem_inter_iff, mem_iInter]
  constructor
  · rintro ⟨hq, hr⟩
    refine ⟨hq, fun i => ?_⟩
    have hz : q ∈ trace.residual i ⁻¹' ({0} : Set ℝ) := by simpa using hr i
    have hh : q ∈ trace.residual i ⁻¹' ({0} : Set ℝ) ∩ trace.region := ⟨hz, hq⟩
    rw [htrace i] at hh
    exact hh.1
  · rintro ⟨hq, hr⟩
    refine ⟨hq, fun i => ?_⟩
    have hh : q ∈ F i ∩ trace.region := ⟨hr i, hq⟩
    rw [← htrace i] at hh
    simpa using hh.1

/-- The potential of the frozen trace is half the sum of squared residuals. -/
noncomputable def potential (trace : AcceptingTrace X Z) (q : X × Z) : ℝ :=
  (∑ i, trace.residual i q ^ 2) / 2

theorem continuousOn_potential (trace : AcceptingTrace X Z) :
    ContinuousOn trace.potential trace.region := by
  unfold potential
  exact (continuousOn_finsetSum Finset.univ fun i _ =>
    (trace.residual_continuous i).pow 2).div_const 2

theorem potential_nonneg (trace : AcceptingTrace X Z) (q : X × Z) :
    0 ≤ trace.potential q :=
  div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (trace.residual i q)) zero_le_two

theorem potential_eq_zero_iff (trace : AcceptingTrace X Z) {q : X × Z}
    (hq : q ∈ trace.region) : trace.potential q = 0 ↔ q ∈ trace.realized := by
  rw [potential, div_eq_zero_iff]
  simpa [hq] using
    Finset.sum_sq_eq_zero_iff Finset.univ (fun i => trace.residual i q)

end AcceptingTrace

/-- Finite coverage by accepting signed traces suffices to find a frozen
accepting trace on a nonempty open input set. Inside the selected compact
output ball its equality tests characterize the graph exactly. -/
theorem exists_frozen_trace_product_neighborhood
    {I X Z : Type*} [Finite I] [Nonempty X] [TopologicalSpace X]
    [MetricSpace Z] [ProperSpace Z]
    (traces : I → AcceptingTrace X Z) (target : X → Z) (htarget : Continuous target)
    (hcover : ∀ x : X, ∃ i, (x, target x) ∈ (traces i).realized)
    (hsound : ∀ i (x : X) (z : Z), (x, z) ∈ (traces i).realized → z = target x) :
    ∃ (i : I) (U : Set X) (K : Set Z), IsOpen U ∧ U.Nonempty ∧ IsCompact K ∧
      U ×ˢ K ⊆ (traces i).region ∧ (∀ u ∈ U, target u ∈ interior K) ∧
      ∀ u ∈ U, ∀ z ∈ K, (∀ j, (traces i).residual j (u, z) = 0) ↔ z = target u := by
  let graph : X → X × Z := fun x => (x, target x)
  let pullback (i : I) : Set X := graph ⁻¹' (traces i).realized
  have hg : Continuous graph := continuous_id.prodMk htarget
  have hlocal (i : I) : IsLocallyClosed (pullback i) :=
    (traces i).locallyClosed_realized.preimage hg
  have hcov : ⋃ i, pullback i = univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := hcover x
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨i, x₀, hx₀⟩ := some_trace_has_interior pullback hlocal hcov
  have hx₀' : x₀ ∈ pullback i := interior_subset hx₀
  have hp₀ : (x₀, target x₀) ∈ (traces i).realized := hx₀'
  have hregion := ((traces i).mem_realized _).mp hp₀
  obtain ⟨W, V, hW, hxW, hV, hyV, hprod⟩ :=
    mem_nhds_prod_iff'.mp ((traces i).region_open.mem_nhds hregion.1)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hyV)
  let K := Metric.closedBall (target x₀) (r / 2)
  let U := (interior (pullback i) ∩ W) ∩ target ⁻¹' Metric.ball (target x₀) (r / 2)
  have hrhalf : 0 < r / 2 := half_pos hr
  have hKV : K ⊆ V := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  refine ⟨i, U, K, (isOpen_interior.inter hW).inter
    (Metric.isOpen_ball.preimage htarget),
    ⟨x₀, ⟨hx₀, hxW⟩, Metric.mem_ball_self hrhalf⟩,
    isCompact_closedBall _ _, ?_, ?_, ?_⟩
  · rintro ⟨x, z⟩ ⟨hx, hz⟩
    exact hprod ⟨hx.1.2, hKV hz⟩
  · intro x hx
    exact interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball hx.2
  · intro x hx z hz
    constructor
    · intro ht
      exact hsound i x z ⟨hprod ⟨hx.1.2, hKV hz⟩, ht⟩
    · rintro rfl
      have hx' : x ∈ pullback i := interior_subset hx.1.1
      exact (((traces i).mem_realized (x, target x)).mp hx').2

end MatrixComplexity.MatrixProductVerification
