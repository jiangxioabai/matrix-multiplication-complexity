import MatrixComplexityLean.VerificationAnalyticRank

/-!
# Reading mixed coefficients from a local affine slice
-/

namespace MatrixComplexity.MatrixProductVerification.AnalyticRank

open Filter Set
open scoped Topology

/-- The mixed derivative of a locally affine left slice reads the slope
coefficient of the right parameter. The pure right part can be arbitrary. -/
theorem mixedDerivative_eq_coefficient_of_local_formula (f : ℝ → ℝ → ℝ)
    (offset : ℝ → ℝ) (slope coefficient : ℝ)
    (hformula : (fun p : ℝ × ℝ => f p.1 p.2) =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))]
      (fun p => offset p.2 + p.1 * (slope + p.2 * coefficient))) :
    deriv (leftSlope f) 0 = coefficient := by
  obtain ⟨U, V, hU, h0U, hV, h0V, hrect⟩ := mem_nhds_prod_iff'.mp hformula
  have hleft : leftSlope f =ᶠ[𝓝 0] (fun t : ℝ => slope + t * coefficient) := by
    filter_upwards [hV.mem_nhds h0V] with t ht
    have hs : (fun s : ℝ => f s t) =ᶠ[𝓝 0]
        (fun s => offset t + s * (slope + t * coefficient)) := by
      filter_upwards [hU.mem_nhds h0U] with s hm
      exact @hrect (s, t) ⟨hm, ht⟩
    have hd := (((hasDerivAt_id' (0 : ℝ)).mul_const (slope + t * coefficient)).const_add (offset t)).deriv
    simpa only [leftSlope, hd, one_mul] using hs.deriv_eq
  rw [hleft.deriv_eq]
  simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const coefficient).const_add slope).deriv

end MatrixComplexity.MatrixProductVerification.AnalyticRank
