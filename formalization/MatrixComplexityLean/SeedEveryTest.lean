import MatrixComplexityLean.SeedClassify
import MatrixComplexityLean.SeedDetectWeights

/-! # Testing one perturbation against every admissible mask -/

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

open Straight
local notation "ι" => RingHom.id ℝ
variable {T : Type} [Fintype T] {S : Straight ℝ (XYZ p d q) T m}
    {u : XY p d q → ℝ} {L : Lens ℝ K} {a : K}

namespace Point
variable (r : Point S u L)
local notation "β₀" => base (jacobian (up L u))

def response (z : Zed p q → ℝ) :=
  r.sys.testGradient (zz (XY p d q) K (Zed p q) (up L z))

theorem all_tests [CharZero K] {U : Set (XY p d q → ℝ)}
    (top : Link.NoRetraction) (hn : normalized S)
    (s : Scaled L r.sys (up L u) a)
    (hd : 0 < d) (hm : m ≤ 2*d) (hu : u ∈ U)
    (h : ∀ A, Regular (records S A) U) (hp : ∀ x ∈ U, holds S x)
    (z : Finset (Fin m) → Zed p q → ℝ)
    (hz : ∀ A, z A ∈ perp (candidate (total (records S A) U)))
    (hg : ∀ A, ∃ j, ¬L.Limited ((a • r.response (z A)) j)) :
    m = 2*d ∧ ∀ x ∈ U, room S x 2 := by
  obtain ⟨y,hy⟩ := weights (fun A => a • r.response (z A)) hg Finset.univ
  let A := r.mask (a • up L y)
  apply r.endpoint top hn s y hd hm hu (h A) hp (z A) (hz A)
  rw [dp_comm,observe,dp_scalar,← dp_scale]
  exact hy A (Finset.mem_univ _)

end Point

end Singular

end MatrixComplexity.LimitedRandomness
