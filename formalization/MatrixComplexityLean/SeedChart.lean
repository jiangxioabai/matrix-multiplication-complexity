import MatrixComplexityLean.SeedSpan
import MatrixComplexityLean.SeedHessianRank

/-! # A continuous local generalized inverse on a rank stratum -/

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

open LinearMap
theorem genInv (M : MapV K I J) :
    ∃ B : MapV K J I, ∀ x, M (B (M x)) = M x := by
  obtain ⟨U,hU⟩ := M.rangeRestrict.exists_rightInverse_of_surjective M.range_rangeRestrict
  obtain ⟨V,hV⟩ := (LinearMap.range M).subtype.exists_leftInverse_of_injective
    (LinearMap.range M).ker_subtype
  refine ⟨U.comp V,fun x => ?_⟩
  have hv : V (M x) = M.rangeRestrict x := LinearMap.congr_fun hV (M.rangeRestrict x)
  rw [comp_apply,hv]
  exact congrArg Subtype.val (LinearMap.congr_fun hU (M.rangeRestrict x))

def invert (M : MapV ℝ J J) : MapV ℝ J J :=
  Matrix.toLin' (LinearMap.toMatrix' M)⁻¹

variable [TopologicalSpace Z] {z : Z} {M : Z → MapV ℝ J J}

theorem inverse_patch (hc : ∀ v, Continuous (fun x => M x v)) (h0 : M z = LinearMap.id) :
    ∀ᶠ x in 𝓝 z, (∀ y, invert (M x) (M x y) = y) ∧
      ∀ y, ContinuousAt (fun r : Z × (J → ℝ) => invert (M r.1) r.2) (x,y) := by
  let A := fun x => LinearMap.toMatrix' (M x)
  have hh : Continuous A := by
    refine continuous_matrix fun i j => ?_
    simp only [A,LinearMap.toMatrix'_apply]
    exact (continuous_apply i).comp (hc _)
  have hn : (A z).det ≠ 0 := by simp [A,h0]
  filter_upwards [hh.matrix_det.continuousAt.eventually_ne hn] with x hx
  have he : ContinuousAt Inv.inv (A x) := continuousAt_matrix_inv _ (by
    simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hx)
  have hv (v : J → ℝ) : ContinuousAt (fun y : Z × (J → ℝ) => invert (M y.1) y.2) (x,v) := by
    have hm : Continuous (fun s : Matrix J J ℝ × (J → ℝ) => s.1.mulVec s.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    have hi := he.comp (f:=fun y : Z × (J → ℝ) => A y.1) (x:=(x,v))
      (hh.comp continuous_fst).continuousAt
    simp only [invert,Matrix.toLin'_apply]
    exact hm.continuousAt.comp (hi.prodMk_nhds continuousAt_snd)
  refine ⟨?_,hv⟩
  intro y
  have h := congrArg (fun N => Matrix.toLin' N y)
    (Matrix.nonsing_inv_mul (A x) (isUnit_iff_ne_zero.mpr hx))
  simpa only [invert,A,Matrix.toLin'_mul,comp_apply,Matrix.toLin'_toMatrix',Matrix.toLin'_one,
    id_apply] using h

end Geometry

end MatrixComplexity.LimitedRandomness
