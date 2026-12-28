import MatrixComplexityLean.SeedThinBook
import MatrixComplexityLean.SeedThinInnerDegree

/-! # Two independent block variables in a shared grid -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Thin
open Construction

namespace Book

variable (B : Book a) [Fintype I] (L : block B ↪ I)
abbrev il : B.Var ↪ I := (inl _ _).trans L
abbrev ir : B.Var ↪ I := (inr _ _).trans L

def axis := B.limit (B.il L) + B.limit (B.ir L)
def select (i j : Fin a) : block B → ℝ := Sum.elim (B.pinAt i) (B.pinAt j)
def reduce (D : Layout p a r) (x : Triple p d) (z : block B → ℝ) :=
  outer D x (B.vec (z ∘ inl _ _)) (B.vec (z ∘ inr _ _))

theorem axis_hit (i : block B) : B.axis L (L i) = B.radix := by
  cases i with
  | inl i =>
    change B.limit _ (B.il L i) + B.limit (B.ir L) (L (.inl i)) = _
    rw [B.at_index (B.il L),B.away (B.ir L) (fun _ e => Sum.inl_ne_inr (L.injective e)),add_zero]
  | inr i =>
    change B.limit (B.il L) (L (.inr i)) + B.limit _ (B.ir L i) = _
    rw [B.away (B.il L) (fun _ e => Sum.inl_ne_inr (L.injective e.symm)),B.at_index (B.ir L),zero_add]

theorem axis_away {i : I} (h : ∀ j, i ≠ L j) : B.axis L i = 0 := by
  rw [axis,Pi.add_apply,B.away _ (fun j => h (.inl j)),B.away _ (fun j => h (.inr j)),add_zero]

theorem fixed (D : Layout p a r) (x : Triple p d) :
    Covered (B.limit (B.il L)) (B.limit (B.ir L))
      (fun t => B.reduce D x (t ∘ L)) := by
  simpa only [add_zero] using! (Covered.fixed x).outer D
    (f:=fun t => B.vec (t ∘ B.il L)) (g:=fun t => B.vec (t ∘ B.ir L))
    (B.degree _) (B.degree _)

theorem complete (D : Layout p a r) {x : Triple p d} (h : Correct x) (z : block B → ℝ) :
    Correct (B.reduce D x z) := outer_true _ _ _ _ h

theorem recovers (D : Layout p a r) (x : Triple p d)
    (h : ∀ z, Correct (B.reduce D x z)) : Correct x :=
  all_parts _ _ fun i j => part_true D x (B.single i) (B.single j) (h (B.select i j))

theorem norm_recovers (D : Layout p a r) (x : Triple p d)
    (h : ∀ z, normTest (B.reduce D x z) = 0) :
    dp (claim x) (claim x) = dp (mul x) (mul x) :=
  all_norm _ _ fun i j => part_norm D x (B.single i) (B.single j) (h (B.select i j))

end Book

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
