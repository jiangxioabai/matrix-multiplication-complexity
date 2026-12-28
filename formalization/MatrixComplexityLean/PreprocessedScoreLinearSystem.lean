import MatrixComplexityLean.PreprocessedScoreRecovery
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The derivative system for recovering normalized score exponentials

The entries of the system only involve the fixed values, the score
frequencies, and derivatives of the attention output. Solving its
nonsingular tail over the gate field then produces all score ratios.
-/

namespace MatrixComplexity.PreprocessedAttention

open Matrix
open scoped ContDiff Matrix

noncomputable section

def derivativeCoefficient (f : ℝ → ℝ) (v freq : ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  v * freq ^ r - ∑ h ∈ Finset.range (r + 1), (r.choose h : ℝ) * iteratedDeriv h f t * freq ^ (r - h)

theorem iteratedDeriv_centered_exponential (f : ℝ → ℝ) (v A freq : ℝ) (r : ℕ) (t : ℝ)
    (hf : ContDiffAt ℝ r f t) :
    iteratedDeriv r (fun u => (v - f u) * (A * Real.exp (freq * u))) t =
      derivativeCoefficient f v freq r t * (A * Real.exp (freq * t)) := by
  let w (u : ℝ) := A * Real.exp (freq * u)
  have hw : ContDiffAt ℝ r w t := by
    dsimp [w]
    exact contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_id).exp)
  have hD (i : ℕ) : iteratedDeriv i w t = freq ^ i * w t := by
    rw [show w = (fun u => A * Real.exp (freq * u)) by rfl, iteratedDeriv_const_mul_field,
      iteratedDeriv_exp_const_mul]
    ring
  have hproduct : iteratedDeriv r (fun u => f u * w u) t =
      (∑ h ∈ Finset.range (r + 1), (r.choose h : ℝ) * iteratedDeriv h f t * freq ^ (r - h)) * w t := by
    rw [show (fun u => f u * w u) = f * w by rfl, iteratedDeriv_mul hf hw, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun h _ => by rw [hD]; ring)
  change iteratedDeriv r (fun u => (v - f u) * w u) t = derivativeCoefficient f v freq r t * w t
  rw [show (fun u => (v - f u) * w u) = (fun u => v * w u) - (fun u => f u * w u) by
    funext u
    exact sub_mul _ _ _,
    iteratedDeriv_sub (contDiffAt_const.mul hw) (hf.mul hw), iteratedDeriv_const_mul_field,
    hD, hproduct, derivativeCoefficient, sub_mul]
  ring

/-- A nonsingular tail system over a smaller field recovers the score
ratios in that field, even when the score values initially live in a
bigger extension. -/
theorem scoreRatios_in_coefficient_field {K F I : Type*} [Field K] [Field F]
    [Fintype I] [DecidableEq I] (incl : K →+* F)
    (M : Matrix I I K) (head : I → K) (x : I → F) {x₀ : F}
    (hx₀ : x₀ ≠ 0) (hdet : M.det ≠ 0)
    (hsystem : (M.map incl).mulVec x = -(x₀ • (incl ∘ head))) :
    ∃ y : I → K, ∀ i, incl (y i) = x i / x₀ := by
  let y := (M⁻¹).mulVec (-head)
  have hMy : M.mulVec y = -head := by
    change M.mulVec ((M⁻¹).mulVec (-head)) = -head
    rw [mulVec_mulVec, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  let N := M.map incl
  have hNy : N.mulVec (incl ∘ y) = -(incl ∘ head) := by
    funext i
    rw [← RingHom.map_mulVec]
    change incl (M.mulVec y i) = -incl (head i)
    rw [hMy, Pi.neg_apply, map_neg]
  have hNdet : N.det ≠ 0 := by
    rw [show N.det = incl M.det from (incl.map_det M).symm]
    exact fun hn => hdet (incl.injective (by simpa only [map_zero] using hn))
  have hNx : N.mulVec (x₀⁻¹ • x) = -(incl ∘ head) := by
    rw [mulVec_smul, hsystem, smul_neg, smul_smul, inv_mul_cancel₀ hx₀, one_smul]
  have hcancel (z : I → F) : (N⁻¹).mulVec (N.mulVec z) = z := by
    rw [mulVec_mulVec, nonsing_inv_mul N (isUnit_iff_ne_zero.mpr hNdet), one_mulVec]
  have hXY := congrArg (fun b => (N⁻¹).mulVec b) (hNy.trans hNx.symm)
  rw [hcancel, hcancel] at hXY
  refine ⟨y, fun i => ?_⟩
  simpa only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using congrFun hXY i

end

end MatrixComplexity.PreprocessedAttention
