import MatrixComplexityLean.SeedInvertNormal

/-! # The conormal section approaches the original graph point -/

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

variable (L : MapV ℝ (XYZ p d q) I) (u : XY p d q → ℝ)
    (E : MapV ℝ (Fin 2) (Fin p)) (F : MapV ℝ (Fin 2) (Fin q))

local notation "M₁" => adj (window L)
local notation "P₁" => rowsP L u E
local notation "R₁" => colsR L u F
local notation "H₁" => lead L E F
local notation "δ₁" => moveBy L u E F

theorem det_near (v x : I → ℝ) (hv : H₁ v=LinearMap.id) :
    ∀ᶠ t in 𝓝 (0:ℝ), det (H₁ (v+t • x)) ≠ 0 := by
  simp_rw [map_add,map_smul,hv,det_line]
  exact (show Continuous (fun t : ℝ => 1+t*tr (H₁ x)+t^2*det (H₁ x)) by fun_prop).continuousAt.eventually_ne
    (by simp)

theorem move_near (v x : I → ℝ) (hv : H₁ v=LinearMap.id) (hp : pull L u v=0) :
    Tendsto (fun t : ℝ => u + δ₁ (v+t • x)) (𝓝 0) (𝓝 u) := by
  have hp₁ : P₁ v=0 := by simp [rowsP,hp]
  have hr₁ : R₁ v=0 := by simp [colsR,hp]
  have ht : ContinuousAt (fun t : ℝ => (1+t*tr (H₁ x)+t^2*det (H₁ x))⁻¹) 0 := by
    apply ContinuousAt.inv₀
    · fun_prop
    · simp
  have ha : ContinuousAt (fun t : ℝ => u+δ₁ (v+t • x)) 0 := by
    apply continuousAt_const.add
    apply continuousAt_pi.mpr
    rintro (⟨i,k⟩|⟨k,j⟩)
    · change ContinuousAt (fun t : ℝ => (-E (adj (solve (H₁ (v+t • x))) (R₁ (v+t • x) k))) i) 0
      apply (continuous_apply i).continuousAt.comp (f:=fun t : ℝ =>
        -E (adj (solve (H₁ (v+t • x))) (R₁ (v+t • x) k)))
      apply ContinuousAt.neg
      apply E.continuous_of_finiteDimensional.continuousAt.comp (f:=fun t : ℝ =>
        adj (solve (H₁ (v+t • x))) (R₁ (v+t • x) k))
      simp only [map_add,map_smul,hv,hr₁,zero_add,Pi.smul_apply,solve,det_line,cof_line,adj_add,
        adj_smul,LinearMap.smul_apply,LinearMap.add_apply]
      refine ContinuousAt.smul continuousAt_id (ContinuousAt.smul ht ?_)
      exact ContinuousAt.add continuousAt_const (ContinuousAt.smul continuousAt_id continuousAt_const)
    change ContinuousAt (fun t : ℝ => (-F (solve (H₁ (v+t • x)) (P₁ (v+t • x) k))) j) 0
    apply (continuous_apply j).continuousAt.comp (f:=fun t : ℝ =>
      -F (solve (H₁ (v+t • x)) (P₁ (v+t • x) k)))
    apply ContinuousAt.neg
    apply F.continuous_of_finiteDimensional.continuousAt.comp (f:=fun t : ℝ =>
      solve (H₁ (v+t • x)) (P₁ (v+t • x) k))
    simp only [map_add,map_smul,hv,hp₁,zero_add,Pi.smul_apply,solve,det_line,cof_line,
      LinearMap.smul_apply,LinearMap.add_apply,LinearMap.id_apply]
    refine ContinuousAt.smul continuousAt_id (ContinuousAt.smul ht ?_)
    exact ContinuousAt.add continuousAt_const (ContinuousAt.smul continuousAt_id continuousAt_const)
  have h0 : δ₁ v=0 := by
    funext i
    cases i <;> simp [moveBy,hp₁,hr₁,together]
  simpa only [zero_smul,add_zero,h0] using ha.tendsto

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
