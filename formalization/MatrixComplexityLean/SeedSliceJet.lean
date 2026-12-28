import MatrixComplexityLean.SeedSliceFrame

/-! # Differentiating only in the measured directions -/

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

structure Jet (B : J → Zed p q → ℝ) (L : Lens ℝ K) (E : Energy K (XYZ p d q)) where
  u : XY p d q → K
  e : Zed p q → K
  w : J → K
  U : XY p d q → Motion K
  W : J → Motion K
  fixed : Fixed B
  tiny : Tiny L e
  regular : ∀ i, RegularMotion L (U i)
  du : ∀ i, (U i).vec u = basisV K i
  wu : ∀ j, (W j).vec u = 0
  dw : ∀ j, (W j).vec w = basisV K j
  uw : ∀ i, (U i).vec w = 0
  common : pull B L.lift (right E.g) = w
  input : ∀ a, Varies E (Motion.combine U a) ((Motion.combine U a).vec (translate u e))
  output : ∀ j, Varies E (W j) ((W j).vec (translate u e))

variable {B : J → Zed p q → ℝ} {L : Lens ℝ K} {E : Energy K (XYZ p d q)}

namespace Jet

variable (r : Jet B L E)
def step (x : XY p d q → K) := Motion.combine r.U x
def lift (x : XY p d q → K) := (r.step x).vec (translate r.u r.e)
def plane {d : ℕ} (B : J → Zed p q → ℝ) (L : Lens ℝ K) (g : J → K) :=
  zz (XY p d q) K (Zed p q) (matrix B L.lift g)
def image (E : Energy K (XYZ p d q)) (B : J → Zed p q → ℝ) (L : Lens ℝ K) :=
  (vertical E).comp (matrix B L.lift)

theorem measure (δ : Motion K) (g : J → K) :
    dp (δ.vec E.g) (plane (d:=d) B L g) = dp (δ.vec r.w) g := by
  rw [← r.common,move_pull _ r.fixed,paired,Link.pair]
  change dp _ 0 + _ = _
  rw [dp_nil,zero_add]; rfl

theorem injective (r : Jet B L E) : Function.Injective (image E B L) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  ext j
  have hh := r.measure (r.W j) a
  rw [r.dw,basis_dp,(r.output j).grad,translated_diff,r.wu,map_zero,zero_add] at hh
  rw [← Energy.form,Energy.swap,plane,vert_pair,← LinearMap.comp_apply] at hh
  rw [show (vertical E).comp (matrix B L.lift) a = 0 from ha,nil_dp] at hh
  exact hh.symm

theorem flat (x : XY p d q → K) (g : J → K) : E.form (r.lift x) (plane B L g) = 0 := by
  rw [Energy.form,lift,step,← (r.input x).grad,r.measure]
  rw [motion_zero r.uw,nil_dp]

end Jet

end Slice

end MatrixComplexity.LimitedRandomness
