import MatrixComplexityLean.SeedAlternating
import MatrixComplexityLean.SeedMotion

/-! # The complementary directions in an alternating block act by scalars -/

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

variable {W : Type} [AddCommGroup W] [Module ℝ W]

variable (A X : W →ₗ[ℝ] V2) (H : W →ₗ[ℝ] End2)

theorem scalar (M : End2) (h : ∀ x : V2, x 0 * M x 1 = x 1 * M x 0) :
    M = M (duo 1 0) 0 • LinearMap.id := by
  have h1 : M (duo 1 0) 1 = 0 := by simpa using h (duo 1 0)
  have h2 : M (duo 0 1) 0 = 0 := by simpa using (h (duo 0 1)).symm
  have h3 : M (duo 0 1) 1 = M (duo 1 0) 0 := by
    simpa [h1,h2] using h (duo 1 0 + duo 0 1)
  apply LinearMap.ext
  intro x
  apply two_ext <;> rw [expand] <;> simp [h1,h2,h3,mul_comm]

theorem skew_scalar (ha : Function.Surjective A)
    (h : ∀ x, dp (X x) (A x)=0) (hn : X ≠ 0)
    (he : ∀ x, dp (X x) (H x (A x))=0) (v) (hv : A v=0) :
    H v = H v (duo 1 0) 0 • LinearMap.id := by
  obtain ⟨a,ha',hg⟩ := skew_two A X ha h hn
  have hx := skew_zero A X ha h v hv
  apply scalar
  intro x
  obtain ⟨w,rfl⟩ := ha x
  have hf := he (w+v)
  rw [map_add,map_add,map_add,hx,hv,add_zero,add_zero,
    LinearMap.add_apply,dp_plus,he,zero_add,hg,dp_two,duo_zero,duo_one] at hf
  apply mul_left_cancel₀ ha'
  linear_combination hf

theorem skew_small (ha : Function.Surjective A)
    (h : ∀ x, dp (X x) (A x)=0) (hn : X ≠ 0)
    (he : ∀ x, dp (X x) (H x (A x))=0) (v) (hv : A v=0)
    (ht : tracePart H v=0) : H v=0 := by
  change tr (H v)=0 at ht
  rw [skew_scalar A X H ha h hn he v hv] at ht ⊢
  simp [tr] at ht
  rw [show H v (duo 1 0) 0=0 by linarith,zero_smul]

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
