import MatrixComplexityLean.SeedScalar

/-! # First terms along a line through the normalized conormal -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Geometry

namespace Double

theorem clear_two (A : End2) (u v : V2) (t : ℝ)
    (h : det (LinearMap.id + t • A) ≠ 0) :
    det (LinearMap.id + t • A) * dp (t • u) (solve (LinearMap.id + t • A) (t • v)) =
      t^2 * (dp u v + t * dp u (cof A v)) := by
  rw [solve,LinearMap.smul_apply,dp_scalar,← mul_assoc,mul_inv_cancel₀ h,one_mul,
    cof_line,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,map_smul,
    dp_plus,dp_scale,dp_scale,dp_scalar,dp_scalar,dp_scalar]
  ring

theorem line_test (A : End2) (u v : V2) (z : ℝ)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), det (LinearMap.id + t • A) ≠ 0 ∧
      t*z = dp (t • u) (solve (LinearMap.id + t • A) (t • v))) :
    z=0 ∧ dp u v=0 ∧ dp u (A v)=0 := by
  have he : ∀ᶠ t in 𝓝[≠] (0:ℝ),
      (1+t*tr A+t^2*det A)*z=t*(dp u v+t*dp u (cof A v)) := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hn
    have hg := clear_two A u v t ht.1
    rw [← ht.2,det_line] at hg
    apply mul_left_cancel₀ (show t ≠ 0 from hn)
    linear_combination hg
  have hz : z=0 := by
    have ha : Continuous (fun t : ℝ => (1+t*tr A+t^2*det A)*z) := by fun_prop
    have hb : Continuous (fun t : ℝ => t*(dp u v+t*dp u (cof A v))) := by fun_prop
    simpa using tendsto_nhds_unique_of_eventuallyEq
      (ha.continuousWithinAt (s:={0}ᶜ) (x:=0)) hb.continuousWithinAt he
  have hh : dp u v=0 ∧ dp u (cof A v)=0 := by
    apply two_coeff
    filter_upwards [he,self_mem_nhdsWithin] with t ht hn
    rw [hz,mul_zero] at ht
    exact (mul_eq_zero.mp ht.symm).resolve_left hn
  refine ⟨hz,hh.1,?_⟩
  simpa [cof,dp_diff,dp_scalar,hh.1] using hh.2

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
