import MatrixComplexityLean.LogFormsCentered
import MatrixComplexityLean.LogFormsFixed

/-! # The logarithmic differential input for real analytic functions -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

/-- Logarithmic differential independence in the dual form used by
the analytic circuit arguments. See Ax, On Schanuel's conjectures,
Theorem 3. All parameters are quantified over, including a possibly
infinite independent family. -/
theorem real_independence : AxLogDifferentials := by
  intro X _ U x₀ ho hc hx
  obtain ⟨K,hK,hR,hc',A,hA⟩ := exists_regular ho hc hx
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  refine ⟨K,hK,hR,A,?_⟩
  intro I b hb hi y
  obtain ⟨D,hD⟩ := real_family ho hx hA hb hi y
  obtain ⟨E,hE,he⟩ := hA.cancel hx D
  exact ⟨E,hE,fun i => (he _ (hb i)).trans (hD i)⟩

theorem real_prescribe {X : Type} [Fintype X] {U : Set (X → ℝ)} {x₀ : X → ℝ}
    (ho : IsOpen U) (hc : IsPreconnected U) (hx : x₀ ∈ U) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℝ K) (A : Chart U K),
      ∀ θ : Scalar X →ₗ[ℚ] ℝ, ∃ D : Derivation ℝ K K,
        (∀ i, D (A.val (fun x => x i)) = 0) ∧
        ∀ f, On U f → A.defect D f = algebraMap ℝ K (θ (shift U x₀ f)) :=
  AxLogDifferentials.prescribe real_independence ho hc hx

end MatrixComplexity.Functional.LogForms
