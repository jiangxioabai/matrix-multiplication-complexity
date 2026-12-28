import MatrixComplexityLean.SeedThinInnerCost

/-! # Tensor powers with explicit, separable entries on a word alphabet -/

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
variable (C : RectangularDecomposition a b a r) (l : ℕ)

def words (a l : ℕ) : Fin (a^l) ≃ (Fin l → Fin a) :=
  Fintype.equivOfCardEq (by simp [Fintype.card_fun])

def repeated (f : Fin r → Fin a × Fin b → ℝ)
    (t : Fin (r^l)) (i : Fin (a^l) × Fin (b^l)) :=
  ∏ j, f (words r l t j) (words a l i.1 j,words b l i.2 j)

theorem rect_words (x : Fin (a^l) × Fin (b^l)) (y : Fin (b^l) × Fin (a^l))
    (z : Zed (a^l) (a^l)) :
    rectangularCoefficients x y z =
    ∏ i, rectangularCoefficients (words a l x.1 i,words b l x.2 i)
      (words b l y.1 i,words a l y.2 i) (words a l z.1 i,words a l z.2 i) := by
  unfold rectangularCoefficients
  split
  · rename_i h
    simp [h.1,h.2.1,h.2.2]
  rename_i h
  symm
  have hi : ∃ i, ¬ (words a l x.1 i = words a l z.1 i ∧
      words b l x.2 i = words b l y.1 i ∧ words a l y.2 i = words a l z.2 i) := by
    by_contra! hh
    exact h ⟨(words _ _).injective (funext fun i => (hh i).1),
      (words _ _).injective (funext fun i => (hh i).2.1),
      (words _ _).injective (funext fun i => (hh i).2.2)⟩
  obtain ⟨i,hi⟩ := hi
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

def powered : RectangularDecomposition (a^l) (b^l) (a^l) (r^l) where
  left := repeated l C.left
  right := repeated l C.right
  output := repeated l C.output
  computes x y z := by
    rw [rect_words]
    simp_rw [C.computes]
    rw [Fintype.prod_sum]
    rw [← (words r l).sum_comp]
    exact Finset.sum_congr rfl fun _ _ => by simp only [repeated,Finset.prod_mul_distrib]

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
