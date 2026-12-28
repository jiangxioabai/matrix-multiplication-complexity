import MatrixComplexityLean.SeedProbes

/-! # Directional responses of an infinitesimally perturbed input -/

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
open Arcs
variable {e : ℝ → Zed p q → ℝ} {v : Zed p q → K}

theorem read_error (u : XY p d q → ℝ) (he : ∀ᶠ t in puncture, down L t v = e t) :
    ∀ᶠ t in puncture, down L t (translate (up L u) v) = translate u (e t) := by
  filter_upwards [he,down_up L u,down_up L (prodVal u),down_add L (prodVal (up L u)) v]
    with t h hu hp ha
  funext i
  cases i with
  | inl j => exact congrFun hu j
  | inr j =>
    rw [← up_prodVal,hp,h,up_prodVal] at ha
    exact congrFun ha j

theorem Point.read_res (r : Point S u L)
    (he : ∀ᶠ t in puncture, down L t r.z = translate u (e t)) (j : T) :
    ∀ᶠ t in puncture, L.read t (S.res L.lift r.o.ops r.z j) = probes S u j (e t) := by
  filter_upwards [he,r.o.res S r.z] with t h hv
  rw [h] at hv
  exact congrFun hv j

theorem Point.read_response (r : Point S u L)
    (he : ∀ᶠ t in puncture, down L t r.z = translate u (e t)) (y : Zed p q → ℝ) (j : T) :
    ∀ᶠ t in puncture, L.read t (r.response y j) = testSlope (probes S u j) y (e t) := by
  let w := zz (XY p d q) ℝ (Zed p q) y
  have hz : r.response y = S.diff L.lift r.o.ops r.z (up L w) := by
    rw [diff,S.forward_eq _ _ r.valid]
    have hw : up L w = zz (XY p d q) K (Zed p q) (up L y) := by
      funext i; cases i <;> simp [w,zz,merge,up]
    rw [hw]; rfl
  have hd := r.o.sim.diff S (x:=fun t => translate u (e t)) (k:=r.z)
    (z:=fun _ => w) (d:=up L w) (fun i => he.mono fun t h => congrFun h i)
    (fun i => L.const _) j
  have ht : Tendsto (fun t => down L t r.z) puncture (𝓝 (graphPoint u)) :=
    tendsto_pi_nhds.mpr r.near
  filter_upwards [hd,he,ht.eventually (r.patch.self_of_nhds.1.eventually real_smooth)]
    with t hd he hv
  rw [he] at hv
  rw [hz,probe_deriv S u (e t) y hv]
  exact hd

end Singular

end MatrixComplexity.LimitedRandomness
