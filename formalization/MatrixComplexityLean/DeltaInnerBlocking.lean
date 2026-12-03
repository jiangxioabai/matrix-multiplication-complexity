import MatrixComplexityLean.DeltaBlockBatching

/-!
# Blocking the inner dimension of a product

Tensoring with a one-row and one-column product increases the inner
dimension and multiplies the number of rank terms by the number of blocks.
-/

noncomputable section

namespace MatrixComplexity.DeltaRule

open scoped BigOperators

/-- The ordinary product construction on coefficient decompositions. -/
def rectangularCoefficientProduct {m n p m' n' p' r r' : ℕ}
    (D : CoefficientDecomposition
      (rectangularCoefficients (I := Fin m) (J := Fin n) (K := Fin p)) (Fin r))
    (E : CoefficientDecomposition
      (rectangularCoefficients (I := Fin m') (J := Fin n') (K := Fin p')) (Fin r')) :
    CoefficientDecomposition (rectangularCoefficients
      (I := Fin (m * m')) (J := Fin (n * n')) (K := Fin (p * p'))) (Fin (r * r')) := by
  let F : CoefficientDecomposition (rectangularCoefficients
      (I := Fin (m * m')) (J := Fin (n * n')) (K := Fin (p * p'))) (Fin r × Fin r') :=
    { left := fun t x => D.left t.1 (splitBlockPair x).1 * E.left t.2 (splitBlockPair x).2
      right := fun t y => D.right t.1 (splitBlockPair y).1 * E.right t.2 (splitBlockPair y).2
      output := fun t z => D.output t.1 (splitBlockPair z).1 * E.output t.2 (splitBlockPair z).2
      computes := by
        intro x y z
        rw [rectangularCoefficients_splitBlock, D.computes, E.computes, Fintype.sum_mul_sum,
          Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring }
  exact F.reindexTerms finProdFinEquiv.symm

/-- A length-(q) inner product has a decomposition with (q) terms. -/
def innerOnlyCoefficients (q : ℕ) :
    CoefficientDecomposition
      (rectangularCoefficients (I := Fin 1) (J := Fin q) (K := Fin 1)) (Fin q) where
  left t x := if x.2 = t then 1 else 0
  right t y := if y.1 = t then 1 else 0
  output _ _ := 1
  computes x y z := by
    have hlo : x.1 = z.1 := Subsingleton.elim _ _
    have hro : y.2 = z.2 := Subsingleton.elim _ _
    rw [Finset.sum_eq_single x.2]
    · simp [rectangularCoefficients, hlo, hro, eq_comm]
    · intro i _ hi
      simp [Ne.symm hi]
    · simp

/-- Use (q) independent inner blocks and retain any smaller inner dimension
by padding. The outer dimensions and output do not change. -/
def enlargeInnerCoefficients {m n p r q a : ℕ} (ha : a ≤ n * q)
    (D : CoefficientDecomposition
      (rectangularCoefficients (I := Fin m) (J := Fin n) (K := Fin p)) (Fin r)) :
    CoefficientDecomposition
      (rectangularCoefficients (I := Fin m) (J := Fin a) (K := Fin p)) (Fin (r * q)) :=
  restrictRectangularShape (by simp) ha (by simp)
    (rectangularCoefficientProduct D (innerOnlyCoefficients q))

/-- When the inner dimension is one, one product serves each output entry. -/
def outerOnlyCoefficients (m p : ℕ) :
    CoefficientDecomposition
      (rectangularCoefficients (I := Fin m) (J := Fin 1) (K := Fin p)) (Fin (m * p)) := by
  let E : CoefficientDecomposition
      (rectangularCoefficients (I := Fin m) (J := Fin 1) (K := Fin p)) (Fin m × Fin p) :=
    { left := fun t x => if x.1 = t.1 then 1 else 0
      right := fun t y => if y.2 = t.2 then 1 else 0
      output := fun t z => if z = t then 1 else 0
      computes := by
        intro x y z
        have hin : x.2 = y.1 := Subsingleton.elim _ _
        rw [Finset.sum_eq_single z]
        · by_cases hL : x.1 = z.1 <;> by_cases hR : y.2 = z.2 <;>
            simp [rectangularCoefficients, hin, hL, hR]
        · intro t _ ht
          simp [Ne.symm ht]
        · simp }
  exact E.reindexTerms finProdFinEquiv.symm

/-- Expanding all inner products gives a decomposition for every rectangular
shape, including shapes with an empty index. -/
def entrywiseRectangularCoefficients (m n p : ℕ) :
    CoefficientDecomposition
      (rectangularCoefficients (I := Fin m) (J := Fin n) (K := Fin p)) (Fin (m * p * n)) :=
  enlargeInnerCoefficients (n := 1) (q := n) (by simp) (outerOnlyCoefficients m p)

end MatrixComplexity.DeltaRule
