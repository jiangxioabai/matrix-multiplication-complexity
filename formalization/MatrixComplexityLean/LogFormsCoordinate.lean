import MatrixComplexityLean.LogFormsExtend

/-! # Choosing one parameter over the other elements of a transcendence basis -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open IntermediateField Set
open scoped IntermediateField.algebraAdjoinAdjoin

theorem coordinate {C K : Type} [Field C] [Field K] [Algebra C K] {z : K}
    (h : Transcendental C z) :
    ∃ E : IntermediateField C K, Transcendental E z ∧
      Algebra.IsAlgebraic (IntermediateField.adjoin E {z}) K := by
  have h₀ : AlgebraicIndepOn C id {z} := by
    exact (algebraicIndependent_singleton_iff (⟨z,rfl⟩ : ({z} : Set K))).mpr h
  obtain ⟨T,ht,hT⟩ := exists_isTranscendenceBasis_superset h₀
  let S := T \ {z}
  have hz : z ∉ S := by simp [S]
  have he : insert z S = T := insert_diff_self_of_mem (ht rfl)
  let E := IntermediateField.adjoin C S
  refine ⟨E,?_,?_⟩
  · have h₁ : AlgebraicIndepOn C id (insert z S) := by rw [he]; exact hT.1
    have h₂ := ((AlgebraicIndepOn.insert_iff hz).mp h₁).2
    rw [Set.image_id] at h₂
    exact h₂.extendScalars E
  · change Algebra.IsAlgebraic ((IntermediateField.adjoin E {z}).restrictScalars C) K
    unfold E
    rw [adjoin_adjoin_left,Set.union_comm,Set.singleton_union,he]
    have hh := hT.isAlgebraic_field
    rw [show Set.range ((↑) : T → K) = T from Subtype.range_coe] at hh
    exact hh

end MatrixComplexity.Functional.LogForms
