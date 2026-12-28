import MatrixComplexityLean.SeedInactiveRank
import MatrixComplexityLean.SeedLiftKernel

/-! # The active forms contain the scaled gradient modulo bounded terms -/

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

structure Point {T : Type} [Fintype T] (S : Straight ℝ (XYZ p d q) T m)
    (u : XY p d q → ℝ) (L : Lens ℝ K) where
  o : Extension realOps L
  z : XYZ p d q → K
  valid : S.valid L.lift o.ops z
  near : ∀ i, L.Near (z i) (graphPoint u i)
  patch : ∀ᶠ x in 𝓝 u, holds S x

open Straight
local notation "ι" => RingHom.id ℝ
variable {T : Type} [Fintype T] {S : Straight ℝ (XYZ p d q) T m}
    {u : XY p d q → ℝ} {L : Lens ℝ K} {a : K}

namespace Point
variable (r : Point S u L)
local notation "β₀" => base (jacobian (up L u))

def sys := S.system L.lift r.o.ops r.z r.valid
def full := S.system ι realOps (graphPoint u) r.patch.self_of_nhds.1
def mask (c : T → K) := active L r.sys c
def forms (c : T → K) := records S (r.mask c)

theorem tangent_zero (c : T → K) (v : Reg (XYZ p d q) m → ℝ)
    (h : quiet S (r.mask c) v) (hv : ∀ i ∈ r.mask c, v (.inr i)=0) :
    L.Limited (dp (r.sys.A (up L v)) (multipliers r.sys c)) := by
  apply limited_sum
  intro i
  by_cases hi : i ∈ r.mask c
  · have he : r.sys.A (up L v) i=0 := quiet_gate S h hv _ i hi
    rw [he,zero_mul]
    exact L.small_zero.limited
  exact (bounded_gate S r.o r.patch.self_of_nhds.1 r.near v i).mul
    (inactive_bound L r.sys c hi)

theorem gradient_kernel (c : T → K) (x : XYZ p d q → ℝ) (hx : r.forms c x=0) :
    L.Limited (dp (r.sys.testGradient (up L x)) c) := by
  obtain ⟨v,hv,ha,hq⟩ := (cut_zero S (r.mask c) x).mp hx
  have he := reverse_rule r.sys c (up L v)
  have hp : r.sys.P (up L v) = up L x := by rw [← hv]; rfl
  have hr : r.sys.R (up L v) = 0 := quiet_up S hq
  rw [hp,hr,nil_dp] at he
  rw [eq_neg_of_add_eq_zero_left he]
  exact (r.tangent_zero c v hq ha).neg

theorem up_base (x : XY p d q → ℝ) :
    up L (base (jacobian u) x) = β₀ (up L x) := by
  funext i
  cases i with
  | inl _ => rfl
  | inr i => exact congrFun (up_cross L u x) i

theorem conormal (s : Scaled L r.sys (up L u) a) (y : T → ℝ)
    (z : Zed p q → ℝ) (hz : z ∈ perp (normals (r.forms (a • up L y)) u)) :
    L.Limited (dp (readG r.sys (a • up L y)) (up L z)) := by
  obtain ⟨x,hx⟩ := (test_out _ u z).mpr hz
  apply s.extend y z x
  have he := r.gradient_kernel (a • up L y) (zz _ _ _ z - base (jacobian u) x)
    (by rw [map_sub]; exact sub_eq_zero.mpr hx.symm)
  have hh (v w : XYZ p d q → ℝ) : up L (v-w)=up L v-up L w := by ext; simp [up]
  have h0 : up L (zz (XY p d q) ℝ (Zed p q) z) = zz _ _ _ (up L z) := by
    funext i; cases i <;> simp [zz,merge,up]
  rwa [hh,h0,up_base] at he

end Point

end Singular

end MatrixComplexity.LimitedRandomness
