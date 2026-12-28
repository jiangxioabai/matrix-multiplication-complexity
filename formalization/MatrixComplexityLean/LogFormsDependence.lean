import MatrixComplexityLean.LogFormsSimple
import MatrixComplexityLean.LogFormsCoordinate

/-! # An algebraic criterion for logarithmic differential dependence -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Polynomial Differential DifferentialAlgebra IntermediateField

variable {E K I : Type} [Field E] [Field K] [Algebra E K]
    [IsAlgClosed K] [CharZero E] {s : Finset I} {j : I}

theorem descended (c : I → E) (y : I → K) (g : K)
    (hj : j ∈ s) (ht : Transcendental E (y j))
    [Algebra.IsAlgebraic (IntermediateField.adjoin E {y j}) K]
    (hy : ∀ i ∈ s, y i ≠ 0)
    (he : ∀ D : Derivation ℤ K K, (∀ a, D (algebraMap E K a) = 0) →
      ∑ i ∈ s, algebraMap E K (c i) * (D (y i) / y i) = D g) :
    ∃ m : I → ℤ, m j ≠ 0 ∧ ∑ i ∈ s, c i * (m i:E) = 0 := by
  let F := E⟮y j⟯
  obtain ⟨d,hd⟩ := generator ht
  obtain ⟨D,hD⟩ := extend_field F K d.deriv
  letI : Differential K := ⟨D⟩
  haveI : DifferentialAlgebra F K := ⟨hD⟩
  have hf (a) : D (algebraMap E K a) = 0 := by
    rw [IsScalarTower.algebraMap_apply E F K,hD]
    change algebraMap F K (algebraMap E F a)′ = 0
    rw [hd.fixed,map_zero]
  have eq := he D hf
  simp only [IsScalarTower.algebraMap_apply E F K] at eq
  exact hd.algebraic c y g eq hy hj rfl

end MatrixComplexity.Functional.LogForms
