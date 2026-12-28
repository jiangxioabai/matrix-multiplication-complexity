import MatrixComplexityLean.GateStationarity

/-!
# Stationary normalized exponential readouts

We differentiate the cross-multiplied identity algebraically. The
resulting coefficients are real numbers, even for nonconstant scores.
-/

noncomputable section

namespace MatrixComplexity.Functional

variable {X I : Type} [Fintype X] [Fintype I] {U : Set (X → ℝ)} {x₀ : X → ℝ}
  {f : Scalar X} {K : Type} [Field K] [Algebra ℝ K]
  {A : Chart U K} {D : Derivation ℝ K K} {θ : Scalar X →ₗ[ℚ] ℝ}

theorem Variation.readout_relation (h : Variation A x₀ θ D) (hf : Fixed A D f)
    (v p : I → Scalar X) (hv : ∀ j, Fixed A D (v j)) (hp : ∀ j, Fixed A D (p j))
    (he : ∀ x ∈ U, (∑ j, v j x * Real.exp (p j x)) = f x * (∑ j, Real.exp (p j x))) :
    ∀ x ∈ U, ∑ j, θ (shift U x₀ (p j)) * ((v j x - f x) * Real.exp (p j x)) = 0 := by
  have left := Moves.total fun j => (h.exp (hp j)).mul_left (hv j)
  have right := (Moves.total fun j => h.exp (hp j)).mul_left hf
  intro x hx
  have hz := sub_eq_zero.mpr (left.same right (fun x hx => he x hx) hx)
  dsimp only at hz
  rw [Finset.mul_sum,← Finset.sum_sub_distrib] at hz
  exact (Finset.sum_congr rfl fun i _ => by ring).trans hz

theorem Variation.normalized_relation (h : Variation A x₀ θ D) (hf : Fixed A D f)
    [Nonempty I] (v p : I → Scalar X) (hv : ∀ j, Fixed A D (v j)) (hp : ∀ j, Fixed A D (p j))
    (he : ∀ x ∈ U, f x = (∑ j, v j x * Real.exp (p j x)) / ∑ j, Real.exp (p j x)) :
    ∀ x ∈ U, ∑ j, θ (shift U x₀ (p j)) * ((v j x - f x) * Real.exp (p j x)) = 0 := by
  apply h.readout_relation hf v p hv hp
  intro x hx
  have hd : 0 < ∑ j, Real.exp (p j x) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [he x hx,div_mul_cancel₀ _ hd.ne']

theorem projection_of_mem {I : Type} [Fintype I] (p : I → Scalar X)
    (h : shift U x₀ f ∈ Submodule.span ℚ (Set.range (fun i => shift U x₀ (p i)))) :
    ∃ a : I → ℚ, ∀ x ∈ U, f x - f x₀ = ∑ i, (a i:ℝ)*(p i x - p i x₀) := by
  obtain ⟨a,he⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h
  refine ⟨a,fun x hx => ?_⟩
  have hh := congrFun he x
  simpa only [Finset.sum_apply,Pi.smul_apply,shift_apply hx,Rat.smul_def] using hh.symm

end MatrixComplexity.Functional
