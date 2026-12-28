import MatrixComplexityLean.SeedScaled

/-! # Scaling the reverse multipliers and the output gradient -/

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

variable {T : Type} [Fintype T] (E : Implicit K (XYZ p d q) X (Fin m) T)
    (c : T → K)

def multipliers := adj (E.R.comp E.V) c
def readG := adj (E.testGradient.comp (zz (XY p d q) K (Zed p q))) c

theorem reverse_rule (v : X → K) :
    dp (E.testGradient (E.P v)) c + dp (E.A v) (multipliers E c) = dp (E.R v) c := by
  rw [multipliers,← adj_spec,Implicit.testGradient,LinearMap.comp_apply,LinearMap.comp_apply,
    ← dp_add,← map_add,E.decompose]

theorem observe (y : Zed p q → K) :
    dp y (readG E c) = dp (E.testGradient (zz (XY p d q) K (Zed p q) y)) c :=
  (adj_spec _ _ _).symm

variable {L : Lens ℝ K}
    {E : Implicit K (XYZ p d q) X (Fin m) T} {u : XY p d q → K}
    {a : K} {z : T → K}
local notation "β₀" => base (jacobian u)
local notation "Z₀" => zz (XY p d q) K (Zed p q)

theorem Scaled.cost (s : Scaled L E u a) (y : T → ℝ) (i j : XY p d q) :
    let c := a • up L y
    L.Limited (dp (E.secondLift (β₀ (basisV K i)) (β₀ (basisV K j))) (multipliers E c)
      - dp (prod2 (basisV K i) (basisV K j)) (readG E c)) := by
  dsimp only
  rw [multipliers,← adj_spec,LinearMap.comp_apply,observe,← dp_sub,dp_scalar,← dp_scale]
  have hh := s.second i j
  rw [← neg_sub,smul_neg]
  exact limited_sum _ fun k => (hh k).neg.mul (L.near_lift _).limited

theorem Scaled.extend (s : Scaled L E u a) (y : T → ℝ)
    (r : Zed p q → ℝ) (x : XY p d q → ℝ)
    (h : L.Limited (dp (E.testGradient (Z₀ (up L r)-β₀ (up L x))) (a • up L y))) :
    L.Limited (dp (readG E (a • up L y)) (up L r)) := by
  rw [map_sub,dp_sub] at h
  rw [dp_comm,observe]
  simpa using h.add (s.on_tangent x y)

end Singular

end MatrixComplexity.LimitedRandomness
