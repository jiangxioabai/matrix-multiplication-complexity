import MatrixComplexityLean.LogFormsField

/-! # Real analytic functions in an algebraically closed differential field -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Set Filter
open scoped Topology Classical
variable {X : Type} [Fintype X] {U : Set (X → ℝ)} {x₀ : X → ℝ} {f g : Scalar X}

theorem exists_regular (ho : IsOpen U) (hc : IsPreconnected U) (hx : x₀ ∈ U) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℝ K) (_ : IsAlgClosed K) (A : Chart U K),
      RegularChart A x₀ := by
  let R := Functions U
  letI : IsDomain R := domain ho hc ⟨_,hx⟩
  let F := FractionRing R
  let K := AlgebraicClosure F
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap ℝ F).injective
  haveI : Algebra.FormallySmooth R F := .of_isLocalization (nonZeroDivisors R)
  haveI : Algebra.FormallyEtale F K := .of_isSeparable F K
  haveI : Algebra.FormallySmooth R K := .comp R F K
  haveI : FaithfulSMul R K := by
    apply (faithfulSMul_iff_algebraMap_injective R K).mpr
    rw [IsScalarTower.algebraMap_eq R F K]
    exact (algebraMap F K).injective.comp (IsFractionRing.injective R F)
  exact ⟨K, inferInstance, inferInstance, inferInstance, meromorphic U K,
    regular_chart K ho hc hx⟩

end MatrixComplexity.Functional.LogForms
