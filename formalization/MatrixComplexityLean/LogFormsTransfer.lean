import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Differential.Basic

/-! # Norm and trace of a relation between differentials -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Differential DifferentialAlgebra

variable {F L : Type} [Field F] [Field L] [Differential F] [Differential L] [Algebra F L]
    [DifferentialAlgebra F L] [CharZero F] [FiniteDimensional F L]
    {I : Type} {s : Finset I}

/-- Sum the equality over the embeddings of the finite field extension. -/
theorem transfer (K : Type) [Field K] [Differential K] [Algebra F K]
    [DifferentialAlgebra F K] [IsAlgClosed K] (c : I → F) (y : I → L) (g : L)
    (hy : ∀ i ∈ s, y i ≠ 0)
    (he : ∑ i ∈ s, algebraMap F L (c i) * logDeriv (y i) = g′) :
    ∑ i ∈ s, c i * logDeriv (Algebra.norm F (y i)) = (Algebra.trace F L g)′ := by
  have eq (σ : L →ₐ[F] K) :
      ∑ i ∈ s, algebraMap F K (c i) * logDeriv (σ (y i)) = (σ g)′ := by
    have h := congrArg σ he
    simpa only [map_sum,map_mul,map_div₀,logDeriv,AlgHom.commutes,
      Differential.algHom_deriv' σ σ.injective] using h
  apply (algebraMap F K).injective
  rw [map_sum,← deriv_algebraMap,trace_eq_sum_embeddings,map_sum]
  conv_rhs => arg 2; ext σ; rw [← eq]
  rw [Finset.sum_comm (s:=Finset.univ)]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [map_mul,← logDeriv_algebraMap,Algebra.norm_eq_prod_embeddings,logDeriv_prod,
    Finset.mul_sum]
  intro σ _
  exact (map_ne_zero_iff σ σ.injective).mpr (hy i hi)

end MatrixComplexity.Functional.LogForms
