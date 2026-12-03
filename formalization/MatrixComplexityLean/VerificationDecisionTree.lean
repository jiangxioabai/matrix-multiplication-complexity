import MatrixComplexityLean.VerificationSignTrace

/-!
# Extracting traces from a finite real sign decision tree

Each node gives its open evaluation domain and the continuous real difference
being compared. Following an accepting branch accumulates strict signs into
an open domain and leaves zero signs as residual equalities.
-/

namespace MatrixComplexity.MatrixProductVerification

open Set

namespace AcceptingTrace

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

private def unrestrictedEqualities (domain : Set (X × Z)) (hopen : IsOpen domain) :
    AcceptingTrace X Z :=
  ⟨domain, hopen, 0, Fin.elim0, fun i => Fin.elim0 i⟩

private def restrict (trace : AcceptingTrace X Z) (domain : Set (X × Z))
    (hopen : IsOpen domain) : AcceptingTrace X Z :=
  ⟨trace.region ∩ domain, trace.region_open.inter hopen, trace.equalities, trace.residual,
    fun i => (trace.residual_continuous i).mono inter_subset_left⟩

private theorem mem_restrict (trace : AcceptingTrace X Z) (domain : Set (X × Z))
    (hopen : IsOpen domain) (q : X × Z) :
    q ∈ (trace.restrict domain hopen).realized ↔ q ∈ domain ∧ q ∈ trace.realized := by
  simp only [mem_realized, restrict, mem_inter_iff]
  tauto

private def addEquality (trace : AcceptingTrace X Z) (domain : Set (X × Z))
    (hopen : IsOpen domain) (difference : X × Z → ℝ) (hcont : ContinuousOn difference domain) :
    AcceptingTrace X Z where
  region := trace.region ∩ domain
  region_open := trace.region_open.inter hopen
  equalities := trace.equalities + 1
  residual := Fin.cons difference trace.residual
  residual_continuous i := Fin.cases
    (by simpa only [Fin.cons_zero] using hcont.mono (inter_subset_right (s := trace.region)))
    (fun j => by simpa only [Fin.cons_succ] using
      (trace.residual_continuous j).mono (inter_subset_left (t := domain))) i

private theorem mem_addEquality (trace : AcceptingTrace X Z) (domain : Set (X × Z))
    (hopen : IsOpen domain) (difference : X × Z → ℝ) (hcont : ContinuousOn difference domain)
    (q : X × Z) :
    q ∈ (trace.addEquality domain hopen difference hcont).realized ↔
      q ∈ domain ∧ difference q = 0 ∧ q ∈ trace.realized := by
  simp only [mem_realized, addEquality, mem_inter_iff, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ]
  tauto

end AcceptingTrace

/-- A finite sign decision tree whose nodes record valid evaluation domains.
An accepting terminal may still require the open domain of its instructions. -/
inductive SignDecisionTree (X Z : Type*) [TopologicalSpace X] [TopologicalSpace Z] where
  | reject
  | accept (domain : Set (X × Z)) (hopen : IsOpen domain)
  | compare (domain : Set (X × Z)) (hopen : IsOpen domain)
      (difference : X × Z → ℝ) (hcont : ContinuousOn difference domain)
      (negative zero positive : SignDecisionTree X Z)

namespace SignDecisionTree

section Topological

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

def accepts : SignDecisionTree X Z → X × Z → Prop
  | .reject, _ => False
  | .accept domain _, q => q ∈ domain
  | .compare domain _ difference _ negative zero positive, q =>
      q ∈ domain ∧ ((difference q < 0 ∧ negative.accepts q) ∨
        (difference q = 0 ∧ zero.accepts q) ∨ (0 < difference q ∧ positive.accepts q))

def traces : SignDecisionTree X Z → List (AcceptingTrace X Z)
  | .reject => []
  | .accept domain hopen => [AcceptingTrace.unrestrictedEqualities domain hopen]
  | .compare domain hopen difference hcont negative zero positive =>
      ((negative.traces.map fun tr => tr.restrict (domain ∩ difference ⁻¹' Iio 0)
        (hcont.isOpen_inter_preimage hopen isOpen_Iio)) ++
      (zero.traces.map fun tr => tr.addEquality domain hopen difference hcont)) ++
      (positive.traces.map fun tr => tr.restrict (domain ∩ difference ⁻¹' Ioi 0)
        (hcont.isOpen_inter_preimage hopen isOpen_Ioi))

theorem accepts_iff_exists_trace (tree : SignDecisionTree X Z) (q : X × Z) :
    tree.accepts q ↔ ∃ tr ∈ tree.traces, q ∈ tr.realized := by
  induction tree with
  | reject => simp [accepts, traces]
  | accept domain hopen =>
    simp [accepts, traces, AcceptingTrace.unrestrictedEqualities]
  | compare domain hopen difference hcont neg zero pos hneg hzero hpos =>
    simp only [accepts, traces, hneg, hzero, hpos]
    constructor
    · rintro ⟨hq, hsign | hsign | hsign⟩
      · obtain ⟨hlt, tr, ht, hr⟩ := hsign
        refine ⟨tr.restrict (domain ∩ difference ⁻¹' Iio 0)
          (hcont.isOpen_inter_preimage hopen isOpen_Iio), ?_, ?_⟩
        · apply List.mem_append_left
          apply List.mem_append_left
          exact List.mem_map.mpr ⟨tr, ht, rfl⟩
        · exact (AcceptingTrace.mem_restrict _ _ _ _).mpr ⟨⟨hq, hlt⟩, hr⟩
      · obtain ⟨heq, tr, ht, hr⟩ := hsign
        refine ⟨tr.addEquality domain hopen difference hcont, ?_, ?_⟩
        · apply List.mem_append_left
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨tr, ht, rfl⟩
        · exact (AcceptingTrace.mem_addEquality _ _ _ _ _ _).mpr ⟨hq, heq, hr⟩
      · obtain ⟨hgt, tr, ht, hr⟩ := hsign
        refine ⟨tr.restrict (domain ∩ difference ⁻¹' Ioi 0)
          (hcont.isOpen_inter_preimage hopen isOpen_Ioi), ?_, ?_⟩
        · apply List.mem_append_right
          exact List.mem_map.mpr ⟨tr, ht, rfl⟩
        · exact (AcceptingTrace.mem_restrict _ _ _ _).mpr ⟨⟨hq, hgt⟩, hr⟩
    · rintro ⟨tr, ht, hr⟩
      rcases List.mem_append.mp ht with ht | ht
      · rcases List.mem_append.mp ht with ht | ht
        · obtain ⟨t, htOriginal, rfl⟩ := List.mem_map.mp ht
          obtain ⟨⟨hq, hlt⟩, hr⟩ := (AcceptingTrace.mem_restrict _ _ _ _).mp hr
          exact ⟨hq, Or.inl ⟨hlt, t, htOriginal, hr⟩⟩
        · obtain ⟨t, htOriginal, rfl⟩ := List.mem_map.mp ht
          obtain ⟨hq, heq, hr⟩ := (AcceptingTrace.mem_addEquality _ _ _ _ _ _).mp hr
          exact ⟨hq, Or.inr (Or.inl ⟨heq, t, htOriginal, hr⟩)⟩
      · obtain ⟨t, htOriginal, rfl⟩ := List.mem_map.mp ht
        obtain ⟨⟨hq, hgt⟩, hr⟩ := (AcceptingTrace.mem_restrict _ _ _ _).mp hr
        exact ⟨hq, Or.inr (Or.inr ⟨hgt, t, htOriginal, hr⟩)⟩

end Topological

/-- A correct finite sign decision tree has an accepting trace that locally
characterizes the graph by its residual equalities. -/
theorem exists_frozen_trace {X Z : Type*} [TopologicalSpace X] [Nonempty X]
    [MetricSpace Z] [ProperSpace Z]
    (tree : SignDecisionTree X Z) (target : X → Z) (htarget : Continuous target)
    (hcorrect : ∀ x z, tree.accepts (x, z) ↔ z = target x) :
    ∃ (trace : AcceptingTrace X Z) (U : Set X) (K : Set Z),
      trace ∈ tree.traces ∧ IsOpen U ∧ U.Nonempty ∧ IsCompact K ∧
      U ×ˢ K ⊆ trace.region ∧ (∀ u ∈ U, target u ∈ interior K) ∧
      ∀ u ∈ U, ∀ z ∈ K, trace.potential (u, z) = 0 ↔ z = target u := by
  classical
  let I := tree.traces.toFinset
  let tr : I → AcceptingTrace X Z := fun i => i.val
  have hcover (x : X) : ∃ i, (x, target x) ∈ (tr i).realized := by
    obtain ⟨t, ht, hq⟩ := (tree.accepts_iff_exists_trace _).mp ((hcorrect x (target x)).mpr rfl)
    exact ⟨⟨t, List.mem_toFinset.mpr ht⟩, hq⟩
  have hsound (i : I) (x : X) (z : Z) (hq : (x, z) ∈ (tr i).realized) : z = target x :=
    (hcorrect x z).mp ((tree.accepts_iff_exists_trace _).mpr ⟨tr i, List.mem_toFinset.mp i.property, hq⟩)
  obtain ⟨i, U, K, hU, hUne, hK, hregion, htargetK, hresidual⟩ :=
    exists_frozen_trace_product_neighborhood tr target htarget hcover hsound
  refine ⟨tr i, U, K, List.mem_toFinset.mp i.property, hU, hUne, hK, hregion, htargetK, ?_⟩
  intro u hu z hz
  have hq : (u, z) ∈ (tr i).region := hregion ⟨hu, hz⟩
  rw [AcceptingTrace.potential_eq_zero_iff _ hq, AcceptingTrace.mem_realized]
  simpa only [hq, true_and] using hresidual u hu z hz

end SignDecisionTree

end MatrixComplexity.MatrixProductVerification
