import MatrixComplexityLean.LogFormsReal
import MatrixComplexityLean.CacheModel
import MatrixComplexityLean.ExponentialReadout
import MatrixComplexityLean.CircuitRationalOutputs
import MatrixComplexityLean.TransformerCacheExponentialDensity

/-!
# A sign criterion for normalized exponential readouts

We can choose the hard instances so that, at the origin, all nonreference
terms of the cross-multiplied relation have the same sign. Applying the
same algebraic variation twice makes the unknown coefficients squares.
This gives the lower bound without reconstructing a differential field.
-/
noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates
open Functional Set Filter CircuitWork Module MatrixProductVerification.ReverseCompiler

variable {X I J K : Type} [Fintype X] [Fintype I] [Field K] [Algebra ℝ K]
  {A : Chart (univ : Set (Data X)) K} {D : Derivation ℝ K K}
  {θ : Scalar X →ₗ[ℚ] ℝ} {s : ℕ}

abbrev center {X : Type} (p : Scalar X) := shift univ 0 p

theorem sign_test (h : Variation A 0 θ D) (p v : I → Scalar X)
    (hp : ∀ i, Fixed A D (p i)) (hv : ∀ i, Fixed A D (v i))
    {r : Scalar X} (hr : Fixed A D r)
    (he : ∀ x, ∑ i, v i x * Real.exp (p i x) = r x)
    (hn : ∀ i, 0 ≤ v i 0) (j : I) (hj : 0 < v j 0) :
    θ (center (p j)) = 0 := by
  let a := fun i => θ (center (p i))
  have one := Moves.total fun i => (h.exp (hp i)).mul_left (hv i)
  have ez : ∀ x, ∑ i, (a i * v i x) * Real.exp (p i x) = 0 := by
    intro x
    have hw := one.same hr.move (fun x _ => he x) (mem_univ x)
    exact (Finset.sum_congr rfl fun i _ => by unfold a center; ring).trans hw
  have two := Moves.total fun i => (h.exp (hp i)).mul_left ((Fixed.const A D (a i)).mul (hv i))
  have hz : ∑ i, (a i)^2 * v i 0 * Real.exp (p i 0) = 0 := by
    have hw := two.same (Fixed.const A D 0).move (fun x _ => ez x) (mem_univ 0)
    exact (Finset.sum_congr rfl fun i _ => by unfold a center; ring).trans hw
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (sq_nonneg (a i)) (hn i)) (Real.exp_pos _).le)).mp hz j (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz').resolve_right
    (Real.exp_pos _).ne')).resolve_right hj.ne')

theorem count_independent_traces
    (f : Data X → Data J) (p : I → Scalar X)
    (hli : LinearIndependent ℚ (fun i => center (p i)))
    (hst : ∀ (K : Type) [Field K] [Algebra ℝ K] (A : Chart univ K)
      (D : Derivation ℝ K K) (θ : Scalar X →ₗ[ℚ] ℝ), Variation A 0 θ D →
      (∀ j, Fixed A D (fun x => f x j)) → ∀ i, θ (center (p i)) = 0)
    (hc : TC univ f s) : Fintype.card I ≤ s := by
  apply tc_lower_of_source univ_nonempty _ hc
  intro t P out hr he
  let g := fun i => center (sourceTrace P id i)
  let S := Submodule.span ℚ (range g)
  have hsub : Submodule.span ℚ (range (fun i => center (p i))) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply rational_span g
    intro θ ht
    obtain ⟨E,inst,alg,A,hA⟩ := MatrixComplexity.Functional.LogForms.real_prescribe isOpen_univ
      (convex_univ (𝕜:=ℝ) (E:=Data X)).isPreconnected (mem_univ 0)
    obtain ⟨D,hD,hd⟩ := hA θ
    have H : Variation A 0 θ D := ⟨isOpen_univ,mem_univ _,hD,hd⟩
    exact hst E A D θ H (fun j => (H.stationary P hr ht (out j)).congr
      isOpen_univ (fun x hx => he x hx j)) i
  letI : Module.Finite ℚ S := Module.Finite.span_of_finite ℚ (finite_range _)
  rw [← finrank_span_eq_card hli]
  exact (Submodule.finrank_mono hsub).trans (by simpa using! (finrank_range_le_card (R:=ℚ) g))

theorem large_independent (n : ℕ) :
    ∃ a : Fin n → ℝ, (∀ i, n+1 < a i) ∧ LinearIndependent ℚ a := by
  obtain ⟨ρ,h₀,h₁,hρ⟩ := exists_transcendental_in_unit_interval
  let C := ((n:ℝ)+2) / ρ^n
  have hc : 0 < C := by unfold C; positivity
  refine ⟨fun i => C * ρ^i.val, fun i => ?_, Fintype.linearIndependent_iff.mpr ?_⟩
  · have h := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h₀.le h₁.le i.isLt.le) hc.le
    have he : C * ρ^n = (n:ℝ)+2 := div_mul_cancel₀ _ (by positivity)
    linarith
  intro q hq i
  let p := ∑ j, Polynomial.C (q j) * Polynomial.X ^ j.val
  have he : Polynomial.aeval ρ p = 0 := by
    apply (mul_eq_zero.mp (show C * Polynomial.aeval ρ p = 0 from ?_)).resolve_left hc.ne'
    simp only [p,map_sum,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,Finset.mul_sum]
    rw [← hq]
    apply Finset.sum_congr rfl
    intro j _
    simp [Rat.smul_def]
    <;> ring
  have hz : p = 0 := (transcendental_iff_injective.mp hρ) (by rw [map_zero,he])
  have hp : p.coeff i.val = q i := by
    simp only [p,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      exact if_neg (fun h' => h (Fin.ext h'.symm))
    · simp
  rw [← hp,hz,Polynomial.coeff_zero]

theorem dual_coordinate {V : Type} [AddCommGroup V] [Module ℚ V] {v : I → V}
    (hv : LinearIndependent ℚ v) (i : I) :
    ∃ θ : V →ₗ[ℚ] ℝ, θ (v i) = 1 ∧ ∀ j, j ≠ i → θ (v j) = 0 := by
  classical
  let f := (Algebra.linearMap ℚ ℝ).comp ((Finsupp.lapply i).comp hv.repr)
  obtain ⟨θ,hθ⟩ := f.exists_extend
  have he (j : I) : θ (v j) = if j = i then 1 else 0 := by
    have hu := DFunLike.congr_fun hθ ⟨v j,Submodule.subset_span (mem_range_self j)⟩
    change θ (v j) = _ at hu
    rw [hu]
    simp only [f,LinearMap.comp_apply]
    rw [hv.repr_eq_single j _ rfl]
    simp [Finsupp.single_apply,apply_ite]
  exact ⟨θ,by simp [he],fun j h => by simp [he,h]⟩

end MatrixComplexity.TransformerCacheUpdates
