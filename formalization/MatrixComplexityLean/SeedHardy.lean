import MatrixComplexityLean.SeedExpressions

/-! # A precise interface to o-minimal choice and compatible derivations -/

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

variable [RCLike F] {o : Alphabet F}

/-- Pointwise interpretation of the two additional symbols. -/
structure Extension (o : Alphabet F) (L : Lens F K) where
  ops : Alphabet K
  unary : ops.unary = o.unary
  exp : ∀ x, ∀ᶠ t in puncture, L.read t (ops.exponential x) = o.exponential (L.read t x)
  log : ∀ x, ∀ᶠ t in puncture, L.read t (ops.logarithm x) = o.logarithm (L.read t x)
  pos : ∀ x, ops.positive x ↔ ∀ᶠ t in puncture, o.positive (L.read t x)

def Compatible (O : Alphabet K) (δ : Motion K) :=
  ∀ x, δ (O.exponential x) = O.exponential x * δ x

theorem Compatible.combine {O : Alphabet K} {D : I → Motion K}
    (h : ∀ i, Compatible O (D i)) (u : I → K) : Compatible O (Motion.combine D u) := by
  intro x
  rw [Motion.combine_apply,Motion.combine_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h i x]; ring

/-- Approximate optimization form of definable choice. With a nonnegative
definable score, the set of points within t² of the infimum is nonempty.
The choice is required only for a finite formula with real parameters. -/
def Skolem (o : Alphabet F) (L : Lens F K) :=
  ∀ {Y : Type} [Fintype Y] {p : Sample F Y → Prop} {s : Sample F Y → F},
    Test o p → Expr o s →
    (∀ᶠ t in puncture, (∃ y, p (t,y)) ∧ ∀ y, p (t,y) → 0 ≤ RCLike.re (s (t,y))) →
    ∃ y : Y → K, ∀ᶠ t in puncture,
      p (t,down L t y) ∧ ∀ z, p (t,z) →
        RCLike.re (s (t,down L t y)) ≤ RCLike.re (s (t,z)) + t^2

/-- In the real case the parameter derivative is ordinary differentiation
of representatives. Over the complexification only base motions are used. -/
structure Coordinates (o : Alphabet F) (K I J : Type) [Field K] (C : Finset F)
    (u : I → F) (w : J → F) where
  L : Lens F K
  ext : Extension o L
  choose : Skolem o L
  t : K
  time : ∀ᶠ r in puncture, L.read r t = ↑r
  U : I → Motion K
  W : J → Motion K
  D : Motion K
  du : ∀ i, (U i).vec (up L u) = basisV K i
  dw : ∀ j, (W j).vec (up L w) = basisV K j
  wu : ∀ j, (W j).vec (up L u) = 0
  uw : ∀ i, (U i).vec (up L w) = 0
  upMotion : ∀ i, BasePlot L (U i)
  wtMotion : ∀ j, BasePlot L (W j)
  constants : ∀ a ∈ C, (∀ i, U i (L.lift a) = 0) ∧ ∀ j, W j (L.lift a) = 0
  scale : D t = 1
  fixed : ∀ a, D (L.lift a) = 0
  derivatives : ∀ x, ∀ᶠ r in puncture,
    HasDerivAt (fun y => L.read y x) (L.read r (D x)) r
  frozen : (∀ i, U i t = 0) ∧ ∀ j, W j t = 0
  compatible : Compatible ext.ops D ∧ (∀ i, Compatible ext.ops (U i)) ∧
    ∀ j, Compatible ext.ops (W j)

/-- Generic coordinates can be chosen in arbitrary nonempty open sets.
The ambient field consists of one-variable definable germs over the real
constants, complexified for semialgebraic operations. The base tuple and
the parameter belong to a definable-closure basis over the finite
coefficient list. The plot conditions record cell data before taking the
derivative limit. -/
def HardyCoordinates (o : Alphabet F) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (C : Finset F) (U : Set (I → F)) (W : Set (J → F)),
    IsOpen U → U.Nonempty → IsOpen W → W.Nonempty →
    ∃ (u : I → F) (_ : u ∈ U) (w : J → F) (_ : w ∈ W) (K : Type)
      (_ : Field K) (_ : CharZero K), Nonempty (Coordinates o K I J C u w)

variable {C : Finset F} {u : I → F} {w : J → F} (b : Coordinates o K I J C u w)

theorem Coordinates.nonzero : b.t ≠ 0 := by
  intro h
  have e := b.scale
  simp [h] at e

theorem Coordinates.small : b.L.Small b.t := by
  have h : Tendsto (fun r : ℝ => (r : F)) puncture (𝓝 0) := by
    simpa using ((RCLike.continuous_ofReal (K:=F)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  exact h.congr' (b.time.mono fun _ e => e.symm)

end MatrixComplexity.LimitedRandomness
