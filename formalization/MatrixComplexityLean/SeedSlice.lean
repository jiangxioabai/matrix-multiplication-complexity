import MatrixComplexityLean.SeedComplete

/-! # Output measurements obtained from an implicit analytic slice -/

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

structure Slice [RCLike F] (L : Lens F K) {T : Type}
    [Fintype T] (S : Implicit K (XYZ p d q) X J T) (I : Type) where
  u : XY p d q → K
  e : Zed p q → K
  res : T → K
  post : MapV K T I
  U : XY p d q → Motion K
  tiny : Tiny L e
  regular : ∀ i, RegularMotion L (U i)
  du : ∀ i, (U i).vec u = basisV K i
  along : ∀ a, S.Along (Motion.combine U a)
    ((Motion.combine U a).vec (translate u e)) res
  fixed : ∀ a v, (Motion.combine U a).vec (post v) = post ((Motion.combine U a).vec v)
  level : ∀ a, (Motion.combine U a).vec (post res) = 0
  onto : Function.Surjective ((post.comp S.testGradient).comp (zz (XY p d q) K (Zed p q)))

variable [RCLike F] {L : Lens F K} {T : Type} [Fintype T]
  {S : Implicit K (XYZ p d q) X J T}
namespace Slice
variable (c : Slice L S I)


def step (a : XY p d q → K) := Motion.combine c.U a
def lift (a : XY p d q → K) := (c.step a).vec (translate c.u c.e)
def readout := (c.post.comp S.testGradient).comp (zz (XY p d q) K (Zed p q))
def extra (x y : XY p d q → K) :=
  (c.step x).vec ((c.step y).vec c.e) - (c.step ((c.step x).vec y)).vec c.e

theorem lift_eq (a : XY p d q → K) : c.lift a =
    base (jacobian c.u) a + zz (XY p d q) K (Zed p q) ((c.step a).vec c.e) := by
  rw [lift,translated_diff,show (c.step a).vec c.u = a from motion_basis c.du a]

theorem lift_step (x y : XY p d q → K) :
    (c.step x).vec (c.lift y) =
      c.lift ((c.step x).vec y) + zz (XY p d q) K (Zed p q) (prod2 x y + c.extra x y) := by
  rw [lift_eq,lift_eq,Motion.vec_add,base_diff,zz_vec,extra,map_add,map_sub,
    show (c.step x).vec c.u = x from motion_basis c.du x]
  abel

theorem error {x y : XY p d q → K} (hx : TameVec L x) (hy : TameVec L y) :
    Tiny L (c.extra x y) := by
  have he := RegularMotion.combine c.regular hx
  exact ((c.tiny.derive (RegularMotion.combine c.regular hy)).derive he).sub
    (c.tiny.derive (RegularMotion.combine c.regular (hy.derive he)))

theorem flat (x : XY p d q → K) : c.post (S.testGradient (c.lift x)) = 0 := by
  have he := c.level x
  rw [c.fixed,(c.along x).errors] at he
  exact he

theorem second (x y : XY p d q → K) :
    c.readout (prod2 x y + c.extra x y) =
      (c.post.comp (S.R.comp S.V)) (S.secondLift (c.lift x) (c.lift y)) := by
  have he := congrArg (Motion.vec (Motion.combine c.U x)) (c.flat y)
  rw [c.fixed,(c.along x).testGradient,Motion.vec_zero] at he
  change c.post (S.testGradient ((c.step x).vec (c.lift y)) -
    S.R (S.V (S.secondLift (c.lift x) (c.lift y)))) = 0 at he
  rw [c.lift_step,map_sub,map_add,map_add,c.flat,zero_add,sub_eq_zero] at he
  exact he

def measurements := L.shadow (LinearMap.range (adj c.readout))

theorem dim : Module.finrank F c.measurements = size I := by
  have hi : Function.Injective (adj c.readout) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply ext_dp
    intro a
    obtain ⟨b,rfl⟩ := (show Function.Surjective c.readout from c.onto) a
    rw [dp_comm,adj_spec,hx,dp_nil,nil_dp]
  rw [measurements,shadow_rank,LinearMap.finrank_range_of_inj hi,Module.finrank_pi]

end Slice

end MatrixComplexity.LimitedRandomness
