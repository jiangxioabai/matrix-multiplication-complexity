import MatrixComplexityLean.SeedThinTestCost
import MatrixComplexityLean.SeedThinFill

/-! # Degree at most two on every line of proposed outputs -/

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

def Quadratic (f : Signal ℝ (XYZ p d q)) :=
  ∀ (y : XY p d q → ℝ) (c h : Zed p q → ℝ),
    Degree (indicator () + indicator ()) (fun t : Unit → ℝ =>
      f (Sum.elim y (c + t () • h)))

variable (P : Fin p ↪ Fin n) (D : Fin d ↪ Fin m) (Q : Fin q ↪ Fin n)
  (y : XY p d q → ℝ) (c h : Zed p q → ℝ)

theorem fill_line :
    Covered (indicator ()) 0 (fun t : Unit → ℝ => fill P D Q (Sum.elim y (c + t () • h))) := by
  constructor
  · intro i k
    cases hi : back P i <;> cases hk : back D k <;>
      simp only [lhs,fill,packed,Sum.elim_inl,hi,hk,readTwo] <;> exact Degree.const _
  · intro k j
    cases hk : back D k <;> cases hj : back Q j <;>
      simp only [rhs,fill,packed,Sum.elim_inr,Sum.elim_inl,hj,hk,readTwo] <;> exact Degree.const _
  rintro ⟨i,j⟩
  cases hi : back P i <;> cases hj : back Q j <;>
    simp only [claim,fill,packed,Sum.elim_inr,hi,hj,readTwo,add_zero] <;> try exact Degree.const _
  exact (Degree.const _).plus ((variable_degree ()).flip _)

variable {z : (Unit → ℝ) → Triple n m} {dl dr : Unit → ℕ}
theorem coated (h : Covered dl dr z) (B : Book a) (E : Layout n a r) (x : block B → ℝ) :
    Covered dl dr (fun t => B.reduce E (z t) x) := by
  simpa only [zero_add] using! h.outer E (e₁:=0) (e₂:=0)
    (f:=fun _ => B.vec (x ∘ inl _ _)) (g:=fun _ => B.vec (x ∘ inr _ _))
    (fun _ => .const _) (fun _ => .const _)

open DeltaRule.RectangularRankPowerProgram
theorem tests_quadratic (T : Book k) (B : Book l) (R : Book r)
    (E : Layout n k j) (F : Layout j l s) (L : Layout j a u) (M : Layout m b v)
    (C : RectangularDecomposition a b a r) (t : block T ⊕ block B → ℝ)
    (w : block T ⊕ R.Var → ℝ) :
    Quadratic (fun x => test₁ T B E F (fill P D Q x) t) ∧
    Quadratic (fun x => test₂ T R E L M C (fill P D Q x) w) := by
  constructor <;> intro y c h
  · simpa only [add_zero] using!
      (coated (coated (fill_line P D Q y c h) T E (t ∘ inl _ _)) B F (t ∘ inr _ _)).norm
  simpa only [add_zero] using! (coated (fill_line P D Q y c h) T E (w ∘ inl _ _)).inner L M C
    (dh:=0) (h:=fun _ => R.vec (w ∘ inr _ _)) (fun _ => Degree.const _)

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
