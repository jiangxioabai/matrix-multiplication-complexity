import MatrixComplexityLean.SeedParameter

/-! # Coordinate motions on definable germs -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

variable [RCLike F] {L : Lens F K}

structure BasePlot (L : Lens F K) (δ : Motion K) : Prop where
  lift : ∀ a, L.Limited (δ (L.lift a))
  real : ∀ x, L.Small x → Plot fun t => RCLike.re (L.read t (δ x))
  imag : ∀ x, L.Small x → Plot fun t => RCLike.im (L.read t (δ x))

theorem BasePlot.small {δ : Motion K} (h : BasePlot L δ) (x) (hx : L.Small x) :
    L.Small (δ x) := by
  have hr : Tendsto (fun t => (RCLike.re (L.read t (δ x)) : F)) puncture (𝓝 0) := by
    simpa [Function.comp_def] using
      ((RCLike.continuous_ofReal (K:=F)).tendsto 0).comp (h.real x hx).limit
  have hi : Tendsto (fun t => (RCLike.im (L.read t (δ x)) : F)) puncture (𝓝 0) := by
    simpa [Function.comp_def] using
      ((RCLike.continuous_ofReal (K:=F)).tendsto 0).comp (h.imag x hx).limit
  simpa [Lens.Small,Lens.Near] using hr.add (hi.mul_const RCLike.I)

theorem BasePlot.regular {δ : Motion K} (h : BasePlot L δ) : RegularMotion L δ where
  small := h.small
  limited x hx := by
    obtain ⟨a,ha⟩ := hx
    have hg := (h.small (x-L.lift a) (by simpa using ha.sub (L.near_lift a))).limited
    simpa using hg.add (h.lift a)

def up (L : Lens F K) (x : I → F) : I → K := fun i => L.lift (x i)
def down (L : Lens F K) (t : ℝ) (x : I → K) : I → F := fun i => L.read t (x i)

theorem down_up (L : Lens F K) (x : I → F) :
    ∀ᶠ t in puncture, down L t (up L x) = x := by
  filter_upwards [eventually_all.mpr fun i => L.const (x i)] with t ht using funext ht

theorem Lens.same {x y : K} (h : ∀ᶠ t in puncture, L.read t x = L.read t y) : x = y := by
  apply sub_eq_zero.mp
  apply L.faithful
  filter_upwards [h,L.sub x y] with t ht he
  simp only [he,ht,sub_self]

theorem Lens.vec_same {x y : I → K} (h : ∀ᶠ t in puncture, down L t x = down L t y) : x = y :=
  funext fun i => L.same (h.mono fun _ he => congrFun he i)

theorem Lens.vec_const {x : I → K} {a : I → F} (h : ∀ᶠ t in puncture, down L t x = a) :
    x = up L a := by
  apply L.vec_same
  filter_upwards [h,down_up L a] with t h h' using h.trans h'.symm

theorem Lens.constant {x : K} {a : F} (h : ∀ᶠ t in puncture, L.read t x = a) :
    x = L.lift a := by
  apply L.same
  filter_upwards [h,L.const a] with t h h' using h.trans h'.symm

theorem down_add (L : Lens F K) (x y : I → K) :
    ∀ᶠ t in puncture, down L t (x+y) = down L t x + down L t y :=
  (eventually_all.mpr fun i => L.add (x i) (y i)).mono fun _ h => funext h

theorem down_dp (L : Lens F K) (x y : I → K) :
    ∀ᶠ t in puncture, L.read t (dp x y) = dp (down L t x) (down L t y) := by
  filter_upwards [L.sum Finset.univ (fun i => x i * y i),
    eventually_all.mpr fun i => L.mul (x i) (y i)] with t ht hu
  exact ht.trans (Finset.sum_congr rfl fun i _ => hu i)

theorem read_nonzero {x : K} (hx : ∀ᶠ t in puncture, L.read t x ≠ 0) : x ≠ 0 := by
  rintro rfl
  obtain ⟨t,ht,he⟩ := (hx.and L.zero).exists
  exact ht he

theorem down_zero (L : Lens F K) (I : Type) : ∀ᶠ t in puncture, down L t (0 : I → K) = 0 :=
  L.zero.mono fun _ he => funext fun _ => he

end MatrixComplexity.LimitedRandomness
