import MatrixComplexityLean.LogFormsExtend
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Independent differential coordinates over the rationals

A transcendence basis of the complex field is infinite. Its polynomial
partial derivatives extend to the fraction field and then to the
algebraic extension. Only finitely many coordinates are used at once.
-/

noncomputable section
namespace MatrixComplexity.AttentionPrecision.Hessian

open Cardinal MvPolynomial Functional.LogForms
open scoped IntermediateField.algebraAdjoinAdjoin

variable {ι : Type} {x : ι → ℂ}

private theorem infinite_of_basis (h : IsTranscendenceBasis ℚ x) : Infinite ι := by
  have ht : Algebra.Transcendental ℚ ℂ := by
    rw [Algebra.transcendental_iff_not_isAlgebraic]
    intro ha
    have hl := Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℂ
    rw [mk_complex,max_eq_right mk_le_aleph0] at hl
    exact aleph0_lt_continuum.not_ge hl
  letI := h.nonempty_iff_transcendental.mpr ht
  have he := h.lift_cardinalMk_eq_max_lift
  simp only [lift_id,mk_complex] at he
  refine ⟨fun hi => aleph0_lt_continuum.not_ge ?_⟩
  rw [he]
  exact sup_le (sup_le mk_le_aleph0 mk_le_aleph0) le_rfl

private theorem dual (h : IsTranscendenceBasis ℚ x) (i : ι) :
    ∃ D : Derivation ℚ ℂ ℂ, D (x i) = 1 ∧ ∀ j, j ≠ i → D (x j) = 0 := by
  let R := Algebra.adjoin ℚ (Set.range x)
  let F := IntermediateField.adjoin ℚ (Set.range x)
  let e : MvPolynomial ι ℚ ≃ₐ[ℚ] R := h.1.aevalEquiv
  let f : R →ₗ[ℚ] R := e.toLinearMap.comp ((pderiv i).toLinearMap.comp e.symm.toLinearMap)
  let d := Derivation.mk' f (by
    intro a b
    change e (pderiv i (e.symm (a*b))) =
      a * e (pderiv i (e.symm b)) + b * e (pderiv i (e.symm a))
    simp [Derivation.leibniz])
  letI : Algebra.IsAlgebraic F ℂ := h.isAlgebraic_field
  haveI : Algebra.FormallySmooth R F := .of_isLocalization (nonZeroDivisors R)
  haveI : Algebra.FormallyEtale F ℂ := .of_isSeparable F ℂ
  haveI : Algebra.FormallySmooth R ℂ := .comp R F ℂ
  obtain ⟨D,hD⟩ := extend ℂ (d.restrictScalars ℤ)
  let D' : Derivation ℚ ℂ ℂ := Derivation.mk' D.toLinearMap.toAddMonoidHom.toRatLinearMap
    (fun a b => D.leibniz a b)
  have hd (j : ι) : D' (x j) = aeval x (pderiv i (X j : MvPolynomial ι ℚ)) := by
    have hv (p : MvPolynomial ι ℚ) :
        algebraMap R ℂ (e p) = aeval x p := h.1.algebraMap_aevalEquiv _
    change D (x j) = _
    conv_lhs => rw [← aeval_X (R:=ℚ) x j,← hv,hD]
    change algebraMap R ℂ (e (pderiv i (e.symm (e (X j))))) = _
    rw [e.symm_apply_apply,hv]
  exact ⟨D',by rw [hd,pderiv_X_self,map_one],fun j hj => by rw [hd,pderiv_X_of_ne hj,map_zero]⟩

/-- Finite subsets of a transcendence basis of ℂ over ℚ, in differential form. -/
def IndependentCoordinates : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A], ∃ (b : A → ℂ) (D : A → Derivation ℚ ℂ ℂ),
    ∀ i j, D i (b j) = if i=j then 1 else 0

theorem independent_coordinates : IndependentCoordinates := by
  intro A _ _
  obtain ⟨ι,x,h⟩ := exists_isTranscendenceBasis' ℚ ℂ
  letI := infinite_of_basis h
  let e : A ↪ ι := (Fintype.equivFin A).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding ι))
  choose D hd hn using dual h
  refine ⟨x ∘ e, D ∘ e, fun i j => ?_⟩
  by_cases he : i = j
  · subst j
    exact (hd _).trans (if_pos rfl).symm
  · exact (hn _ _ (fun he' => he (e.injective he'.symm))).trans (if_neg he).symm

end MatrixComplexity.AttentionPrecision.Hessian
