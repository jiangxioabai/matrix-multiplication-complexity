import MatrixComplexityLean.SeedNearGraph

/-! # The rank inequality for the space selected by a singular arc -/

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

theorem arg_limit (A : Finset (Fin m)) :
    Approaches L (arguments r.sys β₀ A)
      (arguments r.full (base (jacobian u)) A) :=
  near_arguments S r.o r.patch.self_of_nhds.1 r.near r.valid (near_tangent L u) A

theorem coeff_limit (i) : ∃ b ≠ 0, L.Near (r.sys.coeff i) b :=
  regular_coeff S r.o r.patch.self_of_nhds.1 r.near i

theorem rank (hn : normalized S) (c : T → K) :
    linearSize (pull (r.forms c) u) ≤ 2*(r.mask c).card := by
  apply le_trans (active_rank S u (r.mask c) r.patch hn)
  simpa only [linearSize,size,Module.finrank_pi,Fintype.card_sum,Fintype.card_coe,two_mul]
    using! (LinearMap.range (arguments r.full (base (jacobian u)) (r.mask c))).finrank_le

theorem cost [CharZero K] (hn : normalized S) (s : Scaled L r.sys (up L u) a) (y : T → ℝ)
    (h : ∀ M ∈ normals (r.forms (a • up L y)) u, rankOne M) :
    linearSize (pull (r.forms (a • up L y)) u) ≤ (r.mask (a • up L y)).card + d := by
  let c := a • up L y
  let A := r.mask c
  let Q := quad r.sys (up L u) c A
  let P := arguments r.full (base (jacobian u)) A
  have he : L.count Q ≤ 2*d :=
    curvature_bound h (r.conormal s y) (s.gates (r.arg_limit Finset.univ) r.coeff_limit y)
  have hf : 2*linearSize P ≤ size (↥A ⊕ ↥A) + L.count Q :=
    amplified (r.arg_limit A) (active_cost L r.sys c r.coeff_limit)
  simp only [size,Fintype.card_sum,Fintype.card_coe] at hf
  have hr : linearSize (pull (r.forms c) u) ≤ linearSize P := active_rank S u A r.patch hn
  change linearSize (pull (r.forms c) u) ≤ A.card+d
  omega

end Point

end Singular

end MatrixComplexity.LimitedRandomness
