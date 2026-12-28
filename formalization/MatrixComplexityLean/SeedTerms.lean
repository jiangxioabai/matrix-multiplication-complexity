import MatrixComplexityLean.SeedCommonRoot

/-! # Local expansion of a homogeneous expression with linear denominators -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Geometry.Double

variable [Fintype I] {c l : I → ℝ} {a b t z : ℝ}

variable {W : Type} [AddCommGroup W] [Module ℝ W]

def linFrac (f g h : Module.Dual ℝ W) (w : W) := f w * g w / h w

theorem expand_scalar (A B C a b c : ℝ) (hc : C ≠ 0) :
    ∃ r s m : ℝ, ∀ᶠ t in 𝓝[≠] (0:ℝ),
      (A+t*a)*(B+t*b)/(C+t*c) = r + t*s + t^2*(m/(1+t*(c/C))) := by
  refine ⟨A*B/C,(a*B+A*b-A*B*(c/C))/C,(a-A*(c/C))*(b-B*(c/C))/C,?_⟩
  have he : ∀ᶠ t in 𝓝[≠] (0:ℝ), C+t*c ≠ 0 :=
    (show Continuous (fun t : ℝ => C+t*c) by fun_prop).continuousAt.continuousWithinAt
      |>.eventually_ne (by simpa using hc)
  filter_upwards [he] with t ht
  rw [show 1+t*(c/C) = (C+t*c)/C by field_simp]
  field_simp
  ring

structure Simple (W I : Type) [AddCommGroup W] [Module ℝ W] where
  free : Module.Dual ℝ W
  f : I → Module.Dual ℝ W
  g : I → Module.Dual ℝ W
  h : I → Module.Dual ℝ W

namespace Simple
variable (S : Simple W I) (v w : W)
def value := S.free w + ∑ i, linFrac (S.f i) (S.g i) (S.h i) w
def slopes (i : I) : Module.Dual ℝ W := (S.h i v)⁻¹ • S.h i

theorem expansion (h : ∀ i, S.h i v ≠ 0) :
    ∃ (c : I → ℝ) (r s : ℝ), ∀ᶠ t in 𝓝[≠] (0:ℝ),
      S.value (v+t • w) = r + t*s + t^2 * fractions (fun i => S.slopes v i w) c t := by
  choose u y m hm using fun i =>
    expand_scalar (S.f i v) (S.g i v) _ (S.f i w) (S.g i w) (S.h i w) (h i)
  refine ⟨m,S.free v + ∑ i, u i,S.free w + ∑ i, y i,?_⟩
  filter_upwards [eventually_all.mpr hm] with t ht
  have he (i) : linFrac (S.f i) (S.g i) (S.h i) (v+t • w) =
      u i + t*y i + t^2 * (m i / (1+t*S.slopes v i w)) := by
    simpa only [linFrac,map_add,map_smul,smul_eq_mul,slopes,LinearMap.smul_apply,div_eq_inv_mul] using ht i
  rw [value]
  simp only [he,map_add,map_smul,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,fractions]
  ring

end Simple

end Geometry.Double

end MatrixComplexity.LimitedRandomness
