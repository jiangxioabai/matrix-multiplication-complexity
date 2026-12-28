import MatrixComplexityLean.VerificationAnalyticRank
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Mixed chain rule for the translated orthant

When the linear terms of the claim cancel the first-order slack change,
the remaining slack displacement is the product of the two operand
parameters times a fixed direction. Differentiating the first operand
and then the second leaves the fixed-slack Hessian minus one slack slope.
-/

noncomputable section

namespace MatrixComplexity.BatchedTop1

open Filter MatrixProductVerification.AnalyticRank
open scoped ContDiff Topology

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

private theorem hasDerivAt_operandLine (base direction : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => base + u • direction) direction t := by
  simpa using ((hasDerivAt_id t).smul_const direction).const_add base

theorem mixedSlice_eq_secondFDeriv_of_contDiffAt {F : E → ℝ} {base left right : E}
    (hF : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) F base) :
    deriv (leftSlope fun u v => F (base + v • right + u • left)) 0 =
      fderiv ℝ (fderiv ℝ F) base right left := by
  have hline : Tendsto (fun t : ℝ => base + t • right) (𝓝 0) (𝓝 base) := by
    simpa using (hasDerivAt_operandLine base right 0).continuousAt.tendsto
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ F (base + t • right) :=
    (hline.eventually (hF.eventually (by simp))).mono fun _ h => h.differentiableAt (by simp)
  exact mixedSlice_eq_secondFDeriv hnear hF.fderiv_right_succ.differentiableAt_one.hasFDerivAt

/-- At the center of the two-parameter slice, only the mixed slack
displacement contributes to the difference of the two mixed derivatives. -/
theorem mixedSlice_slackDisplacement {F : E × S → ℝ} {base left right : E} {slack correction : S}
    (hF : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) F (base, slack)) :
    deriv (leftSlope fun u v => F (base + v • right + u • left, slack - (u * v) • correction)) 0 =
      deriv (leftSlope fun u v => F (base + v • right + u • left, slack)) 0 -
        fderiv ℝ F (base, slack) (0, correction) := by
  let axis (v : ℝ) := (base + v • right, slack)
  have haxis : HasDerivAt axis (right, 0) 0 :=
    (hasDerivAt_operandLine base right 0).prodMk (hasDerivAt_const (0 : ℝ) slack)
  have haxis_value : axis 0 = (base, slack) := by simp [axis]
  have haxis_filter : Tendsto axis (𝓝 0) (𝓝 (base, slack)) := by
    simpa only [haxis_value] using haxis.continuousAt.tendsto
  have hnear : ∀ᶠ v in 𝓝 (0 : ℝ), DifferentiableAt ℝ F (axis v) :=
    (haxis_filter.eventually (hF.eventually (by simp))).mono fun _ h => h.differentiableAt (by simp)
  let fixedSlope (v : ℝ) := fderiv ℝ F (axis v) (left, 0)
  let slackSlope (v : ℝ) := fderiv ℝ F (axis v) (0, correction)
  have hSlope : HasDerivAt (fun v => fderiv ℝ F (axis v))
      (fderiv ℝ (fderiv ℝ F) (base, slack) (right, 0)) 0 :=
    hF.fderiv_right_succ.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0 haxis haxis_value.symm
  have hfixedDiff : DifferentiableAt ℝ fixedSlope 0 :=
    (hSlope.clm_apply (hasDerivAt_const (0 : ℝ) (left, (0 : S)))).differentiableAt
  have hslackDiff : DifferentiableAt ℝ slackSlope 0 :=
    (hSlope.clm_apply (hasDerivAt_const (0 : ℝ) ((0 : E), correction))).differentiableAt
  have hproduct : HasDerivAt (fun v : ℝ => v * slackSlope v) (slackSlope 0) 0 := by
    simpa using! (hasDerivAt_id (0 : ℝ)).mul hslackDiff.hasDerivAt
  have hfixed : leftSlope (fun u v => F (base + v • right + u • left, slack))
      =ᶠ[𝓝 0] fixedSlope := by
    filter_upwards [hnear] with v hv
    have hline := (hasDerivAt_operandLine (base + v • right) left 0).prodMk
      (hasDerivAt_const (0 : ℝ) slack)
    exact (hv.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp [axis])).deriv
  have hdisplaced : leftSlope (fun u v => F (base + v • right + u • left, slack - (u * v) • correction))
      =ᶠ[𝓝 0] fun v => fixedSlope v - v * slackSlope v := by
    filter_upwards [hnear] with v hv
    have hs : HasDerivAt (fun u : ℝ => slack - (u * v) • correction) (-(v • correction)) 0 := by
      simpa only [zero_sub] using ((hasDerivAt_mul_const (x := (0 : ℝ)) v).smul_const correction).const_sub slack
    have hline := (hasDerivAt_operandLine (base + v • right) left 0).prodMk hs
    have hd := (hv.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp [axis])).deriv
    have hdir : ((left, -(v • correction)) : E × S) = (left, 0) - v • ((0 : E), correction) := by
      apply Prod.ext <;> simp
    change deriv (F ∘ fun u : ℝ => (base + v • right + u • left, slack - (u * v) • correction)) 0 = _
    rw [hd, hdir, map_sub, map_smul, smul_eq_mul] <;> rfl
  rw [hdisplaced.deriv_eq, hfixed.deriv_eq]
  change deriv (fixedSlope - (fun v => v * slackSlope v)) 0 = _
  rw [(hfixedDiff.hasDerivAt.sub hproduct).deriv]
  simp only [slackSlope, haxis_value]

end MatrixComplexity.BatchedTop1
