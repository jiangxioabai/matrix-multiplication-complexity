import MatrixComplexityLean.LogFormsRelation
import MatrixComplexityLean.LogFormsTransfer

/-! # Rational dependence in an algebraic extension of a rational function field -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Differential DifferentialAlgebra IntermediateField

variable {E F K I : Type} [Field E] [Field F] [Field K]
  [Algebra E F] [Algebra F K] [Differential F] [Differential K]
  [DifferentialAlgebra F K] [CharZero E] [CharZero F] [IsAlgClosed K]
  [Algebra.IsAlgebraic F K] {s : Finset I} {j : I} {t : F}

theorem Euler.algebraic (h : Euler E t) (c : I → E) (y : I → K) (g : K)
    (he : ∑ i ∈ s, algebraMap F K (algebraMap E F (c i)) * logDeriv (y i) = g′)
    (hy : ∀ i ∈ s, y i ≠ 0) (hj : j ∈ s) (ht : y j = algebraMap F K t) :
    ∃ m : I → ℤ, m j ≠ 0 ∧ ∑ i ∈ s, c i * (m i:E) = 0 := by
  classical
  let S := insert g (s.image y)
  let L := IntermediateField.adjoin F (S : Set K)
  have hl : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hu : ∀ i ∈ s, y i ∈ L :=
    fun i hi => subset_adjoin F _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem y hi))
  let z (i : I) : L := if hi : i ∈ s then ⟨y i,hu i hi⟩ else 0
  let w : L := ⟨g,subset_adjoin F _ (Finset.mem_insert_self ..)⟩
  have hz (i) (hi : i ∈ s) : algebraMap L K (z i) = y i := by
    simp only [z,dif_pos hi]; rfl
  have h0 (i) (hi : i ∈ s) : z i ≠ 0 := by
    intro e
    exact hy i hi (by rw [← hz _ hi,e,map_zero])
  let a := fun i => algebraMap E F (c i)
  have eq : ∑ i ∈ s, algebraMap F L (a i) * logDeriv (z i) = w′ := by
    apply (algebraMap L K).injective
    rw [map_sum,← deriv_algebraMap]
    apply Eq.trans _ he
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul,← logDeriv_algebraMap,hz i hi]
    rfl
  have e := transfer K a z w h0 eq
  apply h.dependent c (fun i => Algebra.norm F (z i)) (Algebra.trace F L w) e
    (r:=Module.finrank F L) _ Module.finrank_pos
  rw [show z j = algebraMap F L t from Subtype.ext ((hz _ hj).trans ht),Algebra.norm_algebraMap]

end MatrixComplexity.Functional.LogForms
