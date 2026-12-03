import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Stationarity and the derivative in the tilt direction

An interior tilted minimizer has derivative equal to the tilt functional.
Differentiating this relation through a differentiable selection in all
output directions forces the output derivative of the gradient to be
invertible in finite dimension, even if the original zero is singular.
-/

namespace MatrixComplexity.MatrixProductVerification

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equation (8) in dual coordinates for an interior tilted minimum. -/
theorem derivative_eq_tilt_at_interior_minimum
    {K : Set E} {z : E} (hz : z ∈ interior K) {potential : E → ℝ}
    {dPotential : E →L[ℝ] ℝ} (hd : HasFDerivAt potential dPotential z)
    (ell : E →L[ℝ] ℝ) (t : ℝ)
    (hmin : IsMinOn (fun w => potential w - t * ell w) K z) :
    dPotential = t • ell := by
  have hlin : HasFDerivAt (fun w : E => t * ell w) (t • ell) z := by
    have hfun : (⇑(t • ell) : E → ℝ) = fun w => t * ell w := by
      funext w
      rw [smul_apply, smul_eq_mul]
    rw [← hfun]
    exact (t • ell).hasFDerivAt
  have hdifference : dPotential - t • ell = 0 :=
    (hmin.isLocalMin (mem_interior_iff_mem_nhds.mp hz)).hasFDerivAt_eq_zero (hd.sub hlin)
  exact sub_eq_zero.mp hdifference

/-- The derivative of the selected stationary equation in the tilt variable
gives equation (9). The gradient is expressed in primal output coordinates. -/
theorem gradientDerivative_comp_selectionDerivative
    {G selection : E → E} {v : E} {DG Dh : E →L[ℝ] E}
    (hG : HasFDerivAt G DG (selection v)) (hh : HasFDerivAt selection Dh v)
    (t : ℝ) (hstationary : ∀ᶠ w in 𝓝 v, G (selection w) = t • w) :
    DG.comp Dh = t • ContinuousLinearMap.id ℝ E := by
  have hlin : HasFDerivAt (fun w : E => t • w) (t • ContinuousLinearMap.id ℝ E) v := by
    have hfun : (⇑(t • ContinuousLinearMap.id ℝ E) : E → E) = fun w => t • w := by
      funext w
      rw [smul_apply, ContinuousLinearMap.id_apply]
    rw [← hfun]
    exact (t • ContinuousLinearMap.id ℝ E).hasFDerivAt
  exact (hG.comp v hh).unique (hlin.congr_of_eventuallyEq hstationary)

/-- A nonzero tilt forces the output derivative of the gradient to be
bijective on the finite-dimensional output space. -/
theorem gradientDerivative_bijective_of_stationary_selection [FiniteDimensional ℝ E]
    {G selection : E → E} {v : E} {DG Dh : E →L[ℝ] E}
    (hG : HasFDerivAt G DG (selection v)) (hh : HasFDerivAt selection Dh v)
    {t : ℝ} (ht : t ≠ 0) (hstationary : ∀ᶠ w in 𝓝 v, G (selection w) = t • w) :
    Function.Bijective DG := by
  have hD := gradientDerivative_comp_selectionDerivative hG hh t hstationary
  have hsurj : Function.Surjective DG := by
    intro w
    refine ⟨Dh (t⁻¹ • w), ?_⟩
    calc
      DG (Dh (t⁻¹ • w)) = t • (t⁻¹ • w) :=
        DFunLike.congr_fun hD (t⁻¹ • w)
      _ = w := by rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
  have hinj : Function.Injective DG.toLinearMap :=
    LinearMap.injective_iff_surjective.mpr hsurj
  exact ⟨hinj, hsurj⟩

/-- Differentiate a stationary equation twice along two input directions of
the selected graph. The output of the second derivative of the selection
is multiplied by the output block of the gradient derivative. -/
theorem gradientDerivative_mixed_eq_neg
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E → F) (DG : E → E →L[ℝ] F) (path : ℝ → ℝ → E) (left : ℝ → E)
    {x₀ y₀ : ℝ} {right mixed : E} {H : E →L[ℝ] E →L[ℝ] F} (c : F)
    (hleft : ∀ᶠ y in 𝓝 y₀,
      HasDerivAt (fun x => path x y) (left y) x₀)
    (hright : HasDerivAt (path x₀) right y₀)
    (hmixed : HasDerivAt left mixed y₀)
    (hgrad : ∀ᶠ y in 𝓝 y₀, HasFDerivAt G (DG (path x₀ y)) (path x₀ y))
    (hH : HasFDerivAt DG H (path x₀ y₀))
    (hstationary : ∀ᶠ y in 𝓝 y₀, ∀ᶠ x in 𝓝 x₀, G (path x y) = c) :
    DG (path x₀ y₀) mixed = -H right (left y₀) := by
  have hzero : ∀ᶠ y in 𝓝 y₀, DG (path x₀ y) (left y) = 0 := by
    filter_upwards [hleft, hgrad, hstationary] with y hxy hG hconst
    have hcomp := HasFDerivAt.comp_hasDerivAt x₀ hG hxy
    have hzeroDeriv : HasDerivAt (fun _ : ℝ => c) 0 x₀ := hasDerivAt_const x₀ c
    exact hcomp.unique (hzeroDeriv.congr_of_eventuallyEq hconst)
  have hsecond := (HasFDerivAt.comp_hasDerivAt y₀ hH hright).clm_apply hmixed
  have hzeroDeriv : HasDerivAt (fun _ : ℝ => (0 : F)) 0 y₀ := hasDerivAt_const y₀ 0
  have hsum : H right (left y₀) + DG (path x₀ y₀) mixed = 0 :=
    hsecond.unique (hzeroDeriv.congr_of_eventuallyEq hzero)
  exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans hsum)

end MatrixComplexity.MatrixProductVerification
