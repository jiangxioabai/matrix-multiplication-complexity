import MatrixComplexityLean.LogFormsGenerate
import MatrixComplexityLean.LogFormsAlgebraic

/-! # Euler coordinates on a simple transcendental extension -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Polynomial IntermediateField

variable {E K : Type} [Field E] [Field K] [Algebra E K] {z : K}

theorem generator (ht : Transcendental E z) :
    ∃ _ : Differential E⟮z⟯, Euler E (AdjoinSimple.gen E z) := by
  let F := E⟮z⟯
  let t := AdjoinSimple.gen E z
  have hh (p : E[X]) : F.val (aeval t p) = aeval z p := (aeval_algHom_apply F.val t p).symm
  apply generate
  · apply transcendental_iff_injective.mpr
    intro p q h
    apply transcendental_iff_injective.mp ht
    exact (hh p).symm.trans ((congrArg F.val h).trans (hh q))
  intro a
  obtain ⟨p,q,h⟩ := (mem_adjoin_simple_iff E _).mp a.property
  refine ⟨p,q,F.val.injective ?_⟩
  change F.val a = F.val (aeval t p / aeval t q)
  rw [map_div₀,hh,hh]
  exact h

end MatrixComplexity.Functional.LogForms
