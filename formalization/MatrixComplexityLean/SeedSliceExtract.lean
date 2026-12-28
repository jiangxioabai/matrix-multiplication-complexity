import MatrixComplexityLean.SeedSliceJet

/-! # The projected mixed derivative identity on the transverse disk -/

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

namespace Slice
open Link
local notation "ι" => RingHom.id ℝ
variable {B : J → Zed p q → ℝ} {L : Lens ℝ K} {E : Energy K (XYZ p d q)}

namespace Jet
variable (r : Jet B L E)

theorem lift_eq (x : XY p d q → K) : r.lift x =
    base (jacobian r.u) x + zz (XY p d q) K (Zed p q) ((r.step x).vec r.e) := by
  rw [lift,translated_diff,show (r.step x).vec r.u = x from motion_basis r.du x]

def extra (x y : XY p d q → K) :=
  (r.step x).vec ((r.step y).vec r.e) - (r.step ((r.step x).vec y)).vec r.e

theorem lift_step (x y : XY p d q → K) :
    (r.step x).vec (r.lift y) =
      r.lift ((r.step x).vec y) + zz (XY p d q) K (Zed p q) (prod2 x y + r.extra x y) := by
  rw [lift_eq,lift_eq,Motion.vec_add,base_diff,zz_vec,extra,map_add,map_sub,
    show (r.step x).vec r.u = x from motion_basis r.du x]
  abel

theorem error {x y : XY p d q → K} (hx : TameVec L x) (hy : TameVec L y) :
    Tiny L (r.extra x y) := by
  have he := RegularMotion.combine r.regular hx
  exact ((r.tiny.derive (RegularMotion.combine r.regular hy)).derive he).sub
    (r.tiny.derive (RegularMotion.combine r.regular (hy.derive he)))


theorem extract (x y : XY p d q → K) (g : J → K) :
    -E.T (r.lift x) (r.lift y) (plane B L g) =
      dp (image E B L g) (prod2 x y + r.extra x y) := by
  have h := congrArg (fun v => r.step x v) (r.flat y g)
  have hv : Varies E (r.step x) (r.lift x) := r.input x
  have hm : (r.step x).vec (plane (d:=d) B L g) = plane B L ((r.step x).vec g) := by
    rw [plane,zz_vec,move _ r.fixed]; rfl
  change r.step x (E.form _ _) = r.step x 0 at h
  rw [hv.hess,Motion.zero,r.lift_step,hm,r.flat,add_zero] at h
  rw [Energy.form,map_add,dp_add,← Energy.form,← Energy.form,r.flat,zero_add,
    Energy.swap,plane,vert_pair] at h
  exact neg_eq_iff_add_eq_zero.mpr h
end Jet

end Slice

end MatrixComplexity.LimitedRandomness
