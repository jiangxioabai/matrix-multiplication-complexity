import MatrixComplexityLean.SeedCurvatureBound

/-! # Differentiating a scaled family of small equality differences -/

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

namespace Singular

open Geometry

structure Scaled (L : Lens ℝ K) {T : Type} [Fintype T]
    (E : Implicit K (XYZ p d q) X (Fin m) T) (u : XY p d q → K) (a : K) where
  res : T → K
  D : XY p d q → Motion K
  reg : ∀ i, RegularMotion L (D i)
  du : ∀ i, (D i).vec u = basisV K i
  along : ∀ i, E.Along (D i) (base (jacobian u) (basisV K i)) res
  fixed : ∀ i, D i a=0
  tame : TameVec L (a • res)

variable {T : Type} [Fintype T] {L : Lens ℝ K}
    {E : Implicit K (XYZ p d q) X (Fin m) T} {u : XY p d q → K}
    {a : K} {z : T → K}
local notation "β₀" => base (jacobian u)
local notation "Z₀" => zz (XY p d q) K (Zed p q)

theorem scaled_deriv {δ : Motion K} (hr : RegularMotion L δ) (he : δ a=0)
    (h : TameVec L (a • z)) : TameVec L (a • δ.vec z) := by
  have hh := h.derive hr
  intro j
  simpa only [Motion.vec_at,Pi.smul_apply,smul_eq_mul,δ.mul,he,zero_mul,zero_add] using hh j

theorem Scaled.first (s : Scaled L E u a) (i) :
    TameVec L (a • E.testGradient (β₀ (basisV K i))) := by
  have h := scaled_deriv (s.reg i) (s.fixed i) s.tame
  rw [(s.along i).errors] at h
  exact h

theorem Scaled.second (s : Scaled L E u a) (i j) :
    TameVec L (a • (E.testGradient (Z₀ (prod2 (basisV K i) (basisV K j))) -
      E.R (E.V (E.secondLift (β₀ (basisV K i)) (β₀ (basisV K j)))))) := by
  have h := scaled_deriv (s.reg i) (s.fixed i) (s.first j)
  rwa [(s.along i).testGradient,base_diff,Motion.vec_single,map_zero,zero_add,s.du] at h

theorem Scaled.on_tangent (s : Scaled L E u a) (x : XY p d q → ℝ) (y : T → ℝ) :
    L.Limited (dp (E.testGradient (β₀ (up L x))) (a • up L y)) := by
  rw [dp_scalar,← dp_scale]
  have h : TameVec L (a • E.testGradient (β₀ (up L x))) := by
    intro j
    rw [← ext_sum (up L x),map_sum,map_sum,Finset.smul_sum,Finset.sum_apply]
    apply limited_sum
    intro i
    rw [map_smul,map_smul,smul_comm,Pi.smul_apply,smul_eq_mul]
    exact (L.near_lift _).limited.mul (s.first i j)
  exact limited_sum _ fun i => (h i).mul (L.near_lift _).limited

end Singular

end MatrixComplexity.LimitedRandomness
