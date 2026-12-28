import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.Bases

/-!
# Countable local exceptional sets for preprocessed attention

The bad key set quantifies over the value vector before taking the union
over query neighborhoods and batch sizes. The resulting exceptional set
therefore works uniformly for every relevant value vector.
-/

namespace MatrixComplexity.PreprocessedAttention

open MeasureTheory Set

theorem measure_zero_of_countable_projection_families {K A : Type*} [MeasurableSpace K] [Countable A]
    (μ : Measure K) (bad : A → Set K) (target : Set K)
    (hcover : target ⊆ ⋃ a, bad a)
    (hobstruction : ∀ a, μ (bad a) ≠ 0 → False) : μ target = 0 := by
  have hfamily (a : A) : μ (bad a) = 0 := by by_contra h; exact hobstruction a h
  exact measure_mono_null hcover (measure_iUnion_null hfamily)

theorem exists_uniform_null_exceptional_keys {K Q V B : Type*} [MeasurableSpace K]
    [TopologicalSpace Q] [SecondCountableTopology Q] [Countable B]
    (μ : Measure K) (admitsSmall : K → V → B → Set Q → Prop)
    (hrestrict : ∀ k v b {U W : Set Q}, W ⊆ U → admitsSmall k v b U → admitsSmall k v b W)
    (hnull : ∀ b (U : Set Q), IsOpen U → U.Nonempty → μ {k | ∃ v, admitsSmall k v b U} = 0) :
    ∃ Z : Set K, μ Z = 0 ∧
      ∀ k ∉ Z, ∀ v b (U : Set Q), IsOpen U → U.Nonempty → ¬ admitsSmall k v b U := by
  obtain ⟨basis, hcount, hnonempty, hbase⟩ := TopologicalSpace.exists_countable_basis Q
  let Z := ⋃ b : B, ⋃ W ∈ basis, {k | ∃ v, admitsSmall k v b W}
  have hZ : μ Z = 0 := by
    apply measure_iUnion_null
    intro b
    apply (measure_biUnion_null_iff hcount).mpr
    intro W hW
    exact hnull b W (hbase.isOpen hW) (Set.nonempty_iff_ne_empty.mpr (fun he => hnonempty (he ▸ hW)))
  refine ⟨Z, hZ, ?_⟩
  intro k hk v b U hU hne hC
  obtain ⟨W, hW, _, hsub⟩ := hbase.exists_nonempty_subset hne hU
  exact hk (mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨W,
    mem_iUnion.mpr ⟨hW, ⟨v, hrestrict k v b hsub hC⟩⟩⟩⟩)

end MatrixComplexity.PreprocessedAttention
