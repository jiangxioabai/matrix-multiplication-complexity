import Mathlib.Analysis.Real.Cardinality
import MatrixComplexityLean.LogFormsCoordinate
import MatrixComplexityLean.LogFormsSimple

/-! # Algebraic partial derivatives in characteristic zero -/

noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates.Tangent

open Functional.LogForms IntermediateField Differential
open scoped IntermediateField.algebraAdjoinAdjoin

variable {E K Y : Type} [Field E] [Field K] [Algebra E K] [CharZero K]

theorem separate {z : K} (ht : Transcendental E z) :
    ∃ D : Derivation ℤ K K, D z = 1 ∧ ∀ a, D (algebraMap E K a) = 0 := by
  obtain ⟨S,hs,ha⟩ := coordinate ht
  let F := S⟮z⟯
  obtain ⟨d,hd⟩ := generator hs
  obtain ⟨D,hD⟩ := extend_field F K d.deriv
  have hz : z ≠ 0 := by
    intro he
    exact ht (he ▸ isAlgebraic_zero)
  have h₁ : D z = z := by
    change D (algebraMap F K (AdjoinSimple.gen S z)) = _
    rw [hD]
    change algebraMap F K (AdjoinSimple.gen S z)′ = _
    rw [hd.gen]
    rfl
  have hf (a) : D (algebraMap S K a) = 0 := by
    rw [IsScalarTower.algebraMap_apply S F K,hD]
    change algebraMap F K (algebraMap S F a)′ = 0
    rw [hd.fixed,map_zero]
  refine ⟨z⁻¹ • D,?_,fun a => ?_⟩
  · change z⁻¹ * D z = _
    rw [h₁,inv_mul_cancel₀ hz]
  · change z⁻¹ * D (algebraMap E K a) = _
    rw [IsScalarTower.algebraMap_apply E S K,hf,mul_zero]

theorem partials [Algebra ℝ K] [DecidableEq Y] {v : Y → K}
    (h : AlgebraicIndependent ℝ v) (i : Y) :
    ∃ D : Derivation ℤ K K, (∀ a, D (algebraMap ℝ K a) = 0) ∧
      ∀ j, D (v j) = if i = j then 1 else 0 := by
  let S := IntermediateField.adjoin ℝ (v '' {i}ᶜ)
  have ht : Transcendental S (v i) :=
    (h.transcendental_adjoin (s:={i}ᶜ) (i:=i) (by simp)).extendScalars S
  obtain ⟨D,hi,hD⟩ := separate ht
  refine ⟨D,fun a => ?_,fun j => ?_⟩
  · rw [IsScalarTower.algebraMap_apply ℝ S K,hD]
  by_cases he : i = j
  · rw [if_pos he,← he,hi]
  rw [if_neg he]
  have hm : v j ∈ S := IntermediateField.subset_adjoin ℝ _ ⟨j,Ne.symm he,rfl⟩
  exact hD ⟨v j,hm⟩

end MatrixComplexity.TransformerCacheUpdates.Tangent
