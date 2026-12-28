import MatrixComplexityLean.LogFormsReal
import MatrixComplexityLean.AnalyticVariations

/-! # Extracting rational relations from a stationary straight-line program -/

noncomputable section

namespace MatrixComplexity.Functional

open Set PreprocessedAttention MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler

variable {X I J : Type} [Fintype X] {U : Set (X → ℝ)} {x₀ : X → ℝ}
  {f g : Scalar X} {K : Type} [Field K] [Algebra ℝ K]
  {A : Chart U K} {D : Derivation ℝ K K} {θ : Scalar X →ₗ[ℚ] ℝ} {s : ℕ}

private theorem div_ne_mul : Binary.div ≠ Binary.mul := by
  intro h
  have h' := congrFun (congrFun (congrArg Binary.value h) (1 : ℝ)) (2 : ℝ)
  norm_num [Binary.div, Binary.mul] at h'

private theorem log_ne_exp : Unary.log ≠ Unary.exp := by
  intro h
  have h' := congrFun (congrArg Unary.value h) (0 : ℝ)
  simp [Unary.log, Unary.exp] at h'

def sourceTrace (P : Source I s) (ρ : (X → ℝ) → I → ℝ)
    (i : Fin (expLogTracePorts P).length) : Scalar X := fun x =>
  P.toProgram.eval (ρ x) ((expLogTracePorts P).get i)

theorem Variation.stationary_source (h : Variation A x₀ θ D) (P : Source I s)
    (ρ : (X → ℝ) → I → ℝ) (hi : ∀ i, Fixed A D (fun x => ρ x i))
    (hr : ∀ x ∈ U, P.toProgram.StandardRegularAt (ρ x))
    (ha : ∀ i, On U (fun x => P.toProgram.eval (ρ x) i))
    (ht : ∀ i ∈ expLogTracePorts P, θ (shift U x₀ (fun x => P.toProgram.eval (ρ x) i)) = 0)
    (i : Fin s) : Fixed A D (fun x => P.toProgram.eval (ρ x) i) := by
  induction P with
  | empty => exact Fin.elim0 i
  | push prev ins ih =>
    have hp (j : Fin _) : Fixed A D (fun x => prev.toProgram.eval (ρ x) j) := by
      refine ih (fun x hx => (hr x hx).1) (fun a => ha a.succ) ?_ j
      intro a hm
      apply ht a.succ
      rw [expLogTracePorts]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,hm,rfl⟩)
    refine Fin.cases ?_ hp i
    cases ins with
    | constant c => exact Fixed.const A D c
    | input a => exact hi a
    | add a b => exact (hp a).add (hp b)
    | sub a b => exact (hp a).sub (hp b)
    | mul a b => exact (hp a).mul (hp b)
    | div a b =>
      exact (hp a).div (hp b) (fun x hx => ((hr x hx).2.resolve_left div_ne_mul).2) ⟨_,h.mem⟩
    | exp a =>
      apply h.exp_fixed (hp a)
      exact ht a.succ (by simp [expLogTracePorts,gateTracePorts])
    | log a =>
      apply h.log_fixed (hp a) (fun x hx => ((hr x hx).2.resolve_left log_ne_exp).2) (ha 0)
      exact ht 0 (by simp [expLogTracePorts,gateTracePorts])

theorem Variation.stationary (h : Variation A x₀ θ D) (P : Source X s)
    (hr : ∀ x ∈ U, P.toProgram.StandardRegularAt x)
    (ht : ∀ i, θ (shift U x₀ (sourceTrace P id i)) = 0)
    (i : Fin s) : Fixed A D (fun x => P.toProgram.eval x i) := by
  refine h.stationary_source P id h.coord hr (fun j x hx => P.toProgram.analyticAt_eval x (hr x hx) j)
    ?_ i
  intro j hj
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hj
  exact ht k

/-- Testing the annihilator over the rationals yields a rational projection. -/
theorem rational_span (g : I → Scalar X)
    (h : ∀ θ : Scalar X →ₗ[ℚ] ℝ, (∀ i, θ (g i) = 0) → θ f = 0) :
    f ∈ Submodule.span ℚ (range g) := by
  by_contra hn
  let S := Submodule.span ℚ (range g)
  obtain ⟨θ,hθ,hf⟩ := LinearMap.exists_extend_of_notMem (0 : S →ₗ[ℚ] ℝ) hn 1
  have hz : θ f = 0 := h θ fun i =>
    DFunLike.congr_fun hθ ⟨g i,Submodule.subset_span ⟨i,rfl⟩⟩
  exact one_ne_zero (hf.symm.trans hz)

theorem project_of_stationary (ho : IsOpen U)
    (hc : IsPreconnected U) (hx : x₀ ∈ U) (P : Source X s)
    (hr : ∀ x ∈ U, P.toProgram.StandardRegularAt x)
    (out : Fin s)
    (hst : ∀ (K : Type) [Field K] [Algebra ℝ K] (A : Chart U K)
      (D : Derivation ℝ K K) (θ : Scalar X →ₗ[ℚ] ℝ), Variation A x₀ θ D →
      Fixed A D (fun x => P.toProgram.eval x out) → θ (shift U x₀ f) = 0) :
    shift U x₀ f ∈ Submodule.span ℚ (range (fun i => shift U x₀ (sourceTrace P id i))) := by
  obtain ⟨F,hF,hR,A,hA⟩ := MatrixComplexity.Functional.LogForms.real_prescribe ho hc hx
  apply rational_span
  intro θ ht
  obtain ⟨D,hD,he⟩ := hA θ
  have v : Variation A x₀ θ D := ⟨ho,hx,hD,he⟩
  exact hst F A D θ v (v.stationary P hr ht out)

end MatrixComplexity.Functional
