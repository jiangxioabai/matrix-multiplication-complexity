import MatrixComplexityLean.LogFormsIndependent
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Prescribing values on an arbitrary independent family -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Finset
variable {V R K I : Type} [AddCommGroup V] [Module ℚ V] [Field R] [Field K]
    [Algebra R K] [CharZero K] {s : Finset I} {j : I} {f : I → V} {c : I → K}

theorem interpolate {W : Type} [AddCommGroup W] [Module K W] {u : I → W}
    (h : LinearIndependent K u) (b : I → K) :
    ∃ l : W →ₗ[K] K, ∀ i, l (u i) = b i := by
  let l := (Module.Basis.span h).constr K b
  obtain ⟨g,hg⟩ := LinearMap.exists_extend l
  refine ⟨g,fun i => ?_⟩
  have hh := DFunLike.congr_fun hg (Module.Basis.span h i)
  have he : l (Module.Basis.span h i) = b i := Module.Basis.constr_basis ..
  exact (show g (u i) = l (Module.Basis.span h i) by
    simpa only [LinearMap.comp_apply,Submodule.subtype_apply,Module.Basis.coe_span_apply] using hh).trans he

namespace Family

variable (A : Family R K V)

def form (v : V) : Ω[K⁄R] :=
  (A.y v)⁻¹ • KaehlerDifferential.D R K (A.y v) - KaehlerDifferential.D R K (A.x v)

theorem lift (D : Derivation R K K) (v : V) :
    D.liftKaehlerDifferential (A.form v) = A.defect D v := by
  simp only [form,map_sub,map_smul,smul_eq_mul,Derivation.liftKaehlerDifferential_comp_D,
    A.eval,div_eq_inv_mul]

theorem independent_forms [IsAlgClosed K] (h : LinearIndependent ℚ f) :
    LinearIndependent K (fun i => A.form (f i)) := by
  rw [linearIndependent_iff']
  intro s c hc
  apply A.independent (s:=s) (f:=f) ((linearIndependent_iff'.mp h) s)
  intro D
  have he := congrArg D.liftKaehlerDifferential hc
  simpa only [map_sum,map_smul,smul_eq_mul,A.lift,map_zero] using he

theorem prescribe [IsAlgClosed K] (h : LinearIndependent ℚ f) (b : I → K) :
    ∃ D : Derivation R K K, ∀ i, A.defect D (f i) = b i := by
  obtain ⟨l,hl⟩ := interpolate (A.independent_forms h) b
  let D := l.compDer (KaehlerDifferential.D R K)
  refine ⟨D,fun i => ?_⟩
  rw [← A.lift,show D.liftKaehlerDifferential = l from
    Derivation.liftKaehlerDifferential_unique _ _ D.liftKaehlerDifferential_comp]
  exact hl i

end Family

end MatrixComplexity.Functional.LogForms
