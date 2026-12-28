import MatrixComplexityLean.SeedEnergy

/-! # Moving tangent vectors for a translated quadratic graph -/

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

variable [RCLike F] {L : Lens F K} {Z : Type} [Fintype Z]

structure RegularMotion (L : Lens F K) (δ : Motion K) : Prop where
  small : ∀ x, L.Small x → L.Small (δ x)
  limited : ∀ x, L.Limited x → L.Limited (δ x)

theorem Lens.small_add {x y : K} (hx : L.Small x) (hy : L.Small y) : L.Small (x+y) := by
  simpa using hx.add hy

theorem Lens.small_sub {x y : K} (hx : L.Small x) (hy : L.Small y) : L.Small (x-y) := by
  simpa using hx.sub hy

theorem Lens.cancel_right {x y : K} (hx : L.Small (x+y)) (hy : L.Small y) : L.Small x := by
  simpa using small_sub hx hy

theorem Lens.cancel_left {x y : K} (hx : L.Small (x+y)) (hy : L.Small x) : L.Small y := by
  simpa using small_sub hx hy

theorem Lens.cancel_limit {x y : K} {z : F} (h : L.Small (x+y)) (g : L.Near y z) :
    L.Near (-x) z := by
  simpa using g.sub h

def TameVec (L : Lens F K) (v : I → K) := ∀ i, L.Limited (v i)
def Tiny (L : Lens F K) (v : I → K) := ∀ i, L.Small (v i)

theorem TameVec.derive {δ : Motion K} {x : I → K} (h : TameVec L x)
    (hδ : RegularMotion L δ) : TameVec L (δ.vec x) :=
  fun i => hδ.limited _ (h i)

theorem Tiny.derive {δ : Motion K} {x : I → K} (h : Tiny L x)
    (hδ : RegularMotion L δ) : Tiny L (δ.vec x) :=
  fun i => hδ.small _ (h i)

theorem Tiny.tame {x : I → K} (h : Tiny L x) : TameVec L x := fun i => (h i).limited

theorem Tiny.sub {x y : I → K} (h : Tiny L x) (hy : Tiny L y) : Tiny L (x-y) :=
  fun i => small_sub (h i) (hy i)

theorem Tiny.add {x y : I → K} (h : Tiny L x) (hy : Tiny L y) : Tiny L (x+y) :=
  fun i => small_add (h i) (hy i)

theorem Tiny.dot {x y : I → K} (hx : Tiny L x) (hy : TameVec L y) :
    L.Small (dp x y) := small_dp hx hy

theorem Tiny.dot' {x y : I → K} (hx : Tiny L x) (hy : TameVec L y) :
    L.Small (dp y x) := by rw [dp_comm]; exact hx.dot hy

/-- The derivative of an exact tangent along a moving input contains a
vertical mixed product. The variation of the common error is small. -/
structure LiftAlong (L : Lens F K) (E : Energy K (I⊕Z)) (P : MapV K I Z)
    (M : (I → K) → (I → K) → Z → K) (a : I → K) where
  δ : Motion K
  reg : RegularMotion L δ
  err : Z → K
  tiny : Tiny L err
  shift : ∀ x, δ.vec (base P x) = base P (δ.vec x) + zz I K Z (M a x)
  varies : Varies E δ (base P a + zz I K Z err)

structure Moving (L : Lens F K) (E : Energy K (I⊕Z)) (P : MapV K I Z)
    (M : (I → K) → (I → K) → Z → K) : Prop where
  stationary : ∀ x, TameVec L x → L.Small (dp E.g (base P x))
  lift : ∀ a, TameVec L a → Nonempty (LiftAlong L E P M a)

variable {E : Energy K (I⊕Z)} {P : MapV K I Z} {M : (I → K) → (I → K) → Z → K}
  {a b : I → K}

def LiftAlong.dir (h : LiftAlong L E P M a) := base P a + zz I K Z h.err

theorem LiftAlong.first (h : LiftAlong L E P M a) (hm : Moving L E P M)
    (hb : TameVec L b) (hz : M a b = 0) : L.Small (E.form h.dir (base P b)) := by
  have he := h.reg.small _ (hm.stationary b hb)
  rw [h.δ.dot,h.varies.grad,h.shift,hz,map_zero,add_zero] at he
  exact cancel_right he (hm.stationary _ (hb.derive h.reg))

theorem Energy.plus (E : Energy K X) (x y z : X → K) :
    E.form x (y+z) = E.form x y + E.form x z := dp_plus _ _ _

theorem Energy.swap (E : Energy K X) (x y : X → K) :
    E.form x y = E.form y x := E.symm x y

end MatrixComplexity.LimitedRandomness
