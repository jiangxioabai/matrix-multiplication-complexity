import MatrixComplexityLean.SeedThinVolume
import MatrixComplexityLean.SeedThinDiagonal

/-! # The two scalar checks recover the original product on every common success set -/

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
open DeltaRule.RectangularRankPowerProgram
variable (T : Book k) (B : Book l) (R : Book r)
    (E : Layout n k p) (F : Layout p l s) (L : Layout p a u) (M : Layout d b v)
    (C : RectangularDecomposition a b a r) (x : Triple n d)

def test₁ (t : block T ⊕ block B → ℝ) :=
  normTest (B.reduce F (T.reduce E x (t ∘ inl _ _)) (t ∘ inr _ _))
def test₂ (t : block T ⊕ R.Var → ℝ) :=
  innerTest L M (T.reduce E x (t ∘ inl _ _)) C (R.vec (t ∘ inr _ _))

theorem test₁_degree : Degree (normBox T B) (test₁ T B E F x) := by
  have h := (T.fixed (inl (block T) (block B)) E x).outer F
    (f:=fun t => B.vec (t ∘ B.il (inr _ _))) (g:=fun t => B.vec (t ∘ B.ir (inr _ _)))
    (B.degree _) (B.degree _)
  have he := h.norm
  rw [add_add_add_comm (B.limit _),add_comm (B.limit _ + B.limit _)] at he
  rw [← norm_degree T B]
  exact he

theorem test₂_degree : Degree (innerBox T R) (test₂ T R E L M C x) := by
  rw [← inner_degree T R]
  exact (T.fixed (inl (block T) R.Var) E x).inner L M C
    (h:=fun t => R.vec (t ∘ inr _ _)) (R.degree _)

theorem tests_correct (h : Correct x) :
    (∀ t, test₁ T B E F x t = 0) ∧ ∀ t, test₂ T R E L M C x t = 0 :=
  ⟨fun _ => norm_correct _ (B.complete F (T.complete E h _) _),
    fun _ => inner_correct _ _ _ _ _ (T.complete E h _)⟩

theorem recover (hn : ∀ t, test₁ T B E F x t = 0) (hi : ∀ t, test₂ T R E L M C x t = 0) :
    Correct x := by
  apply T.recovers E
  intro z
  apply forces
  · exact B.norm_recovers F _ fun w => hn (Sum.elim z w)
  exact orthogonal L M _ C fun t =>
    ⟨_,R.single t,hi (Sum.elim z (R.pinAt t))⟩

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
