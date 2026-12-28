import MatrixComplexityLean.SeedSum

/-! # Recovering the entire output with the input held fixed -/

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

structure FixedInput (L : Lens ℝ K) (E : Energy K (XYZ p d q)) where
  u : XY p d q → K
  e : Zed p q → K
  w : Zed p q → K
  U : XY p d q → Motion K
  W : Zed p q → Motion K
  tiny : Tiny L e
  regular : ∀ i, RegularMotion L (U i)
  du : ∀ i, (U i).vec u = basisV K i
  wu : ∀ j, (W j).vec u = 0
  dw : ∀ j, (W j).vec w = basisV K j
  uw : ∀ i, (U i).vec w = 0
  common : ∀ j, E.g (.inr j) = w j
  input : ∀ a, Varies E (Motion.combine U a) ((Motion.combine U a).vec (translate u e))
  output : ∀ j, Varies E (W j) ((W j).vec (translate u e))

variable {L : Lens ℝ K} {E : Energy K (XYZ p d q)}

namespace FixedInput
variable (r : FixedInput L E)

def step (x : XY p d q → K) := Motion.combine r.U x
def lift (x : XY p d q → K) := (r.step x).vec (translate r.u r.e)
def measure (i : Zed p q) := (r.W i).vec r.e

theorem vertical_eq (i : Zed p q) (g : Zed p q → K) :
    dp ((r.W i).vec E.g) (zz (XY p d q) K (Zed p q) g) = g i := by
  have h : (fun j => (r.W i).vec E.g (.inr j)) = basisV K i := by
    simp only [Motion.vec_at,r.common]; exact r.dw i
  rw [Link.pair]
  change dp _ 0 + dp (fun j => (r.W i).vec E.g (.inr j)) g = _
  rw [h,dp_nil,zero_add,basis_dp]

theorem dual (i : Zed p q) (g : Zed p q → K) :
    E.form (zz (XY p d q) K (Zed p q) g)
      (zz (XY p d q) K (Zed p q) (r.measure i)) = g i := by
  have h := r.vertical_eq i g
  rw [(r.output i).grad,translated_diff,r.wu,map_zero,zero_add] at h
  rw [Energy.swap]
  exact h

theorem flat (x : XY p d q → K) (g : Zed p q → K) :
    E.form (r.lift x) (zz (XY p d q) K (Zed p q) g) = 0 := by
  have he : (fun j => (r.step x).vec E.g (.inr j)) = 0 := by
    simp only [Motion.vec_at,r.common]
    exact motion_zero r.uw x
  unfold Energy.form lift step
  rw [← (r.input x).grad,Link.pair]
  change dp _ 0 + dp (fun j => (r.step x).vec E.g (.inr j)) g = _
  rw [he,dp_nil,nil_dp,add_zero]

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

theorem extract (x y : XY p d q → K) (i : Zed p q) :
    -E.T (r.lift x) (r.lift y) (zz (XY p d q) K (Zed p q) (r.measure i)) =
      (prod2 x y + r.extra x y) i := by
  have h := congrArg (fun v => r.step x v) (r.flat y (r.measure i))
  have hv : Varies E (r.step x) (r.lift x) := r.input x
  change r.step x (E.form _ _) = r.step x 0 at h
  rw [hv.hess,Motion.zero,r.lift_step,zz_vec,r.flat,add_zero] at h
  rw [Energy.form,map_add,dp_add,← Energy.form,← Energy.form,r.flat,r.dual,zero_add] at h
  exact neg_eq_iff_add_eq_zero.mpr h

end FixedInput

end MatrixComplexity.LimitedRandomness
