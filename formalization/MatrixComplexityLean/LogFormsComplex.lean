import MatrixComplexityLean.LogFormsReal
import MatrixComplexityLean.HigherComplexField

/-! # Fixing the field of complex constants -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open TensorAttention

theorem complex_independence : ComplexLogDifferentials := by
  intro X _ U x₀ ho hc hx
  obtain ⟨K,hK,hR,hc',A,hA⟩ := exists_regular ho hc hx
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  let i : ℂ →ₐ[ℝ] K := IsAlgClosed.lift
  refine ⟨K,hK,hR,A,i,?_⟩
  intro I b hb hi y
  obtain ⟨D,hD⟩ := real_family ho hx hA hb hi y
  obtain ⟨E,hE,he⟩ := hA.cancel hx D
  exact ⟨E,hE,vanish_over i E,fun j => (he _ (hb j)).trans (hD j)⟩

end MatrixComplexity.Functional.LogForms
