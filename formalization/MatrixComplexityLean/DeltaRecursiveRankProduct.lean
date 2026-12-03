import MatrixComplexityLean.DeltaRankBlockProducts
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Semantic correctness of recursive fast rectangular products

An index is a tuple of block positions. A recursive call removes one
position, computes the products requested by the fixed rank decomposition,
and combines the results. The base case uses one scalar multiplication.
-/

noncomputable section

namespace MatrixComplexity.DeltaRule

open scoped BigOperators

variable {I J K R : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype R]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

private def tupleBlock {I J : Type*} {k : ℕ}
    (A : Matrix (Fin (k + 1) → I) (Fin (k + 1) → J) ℝ) (z : I × J) :
    Matrix (Fin k → I) (Fin k → J) ℝ :=
  A.submatrix (Fin.cons (α := fun _ => I) z.1) (Fin.cons (α := fun _ => J) z.2)

private theorem tupleBlock_mul {k : ℕ}
    (A : Matrix (Fin (k + 1) → I) (Fin (k + 1) → J) ℝ)
    (B : Matrix (Fin (k + 1) → J) (Fin (k + 1) → K) ℝ) (z : I × K) :
    tupleBlock (A * B) z = ∑ j, tupleBlock A (z.1, j) * tupleBlock B (j, z.2) := by
  ext i l
  simp only [tupleBlock, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.sum_apply]
  let f (t : Fin (k + 1) → J) := A (Fin.cons (α := fun _ => I) z.1 i) t *
    B t (Fin.cons (α := fun _ => K) z.2 l)
  let e := Fin.consEquiv (fun _ : Fin (k + 1) => J)
  exact (e.sum_comp f).symm.trans (Fintype.sum_prod_type (f ∘ e))

private theorem tupleBlock_mul_coefficients {k : ℕ}
    (D : CoefficientDecomposition (rectangularCoefficients (I := I) (J := J) (K := K)) R)
    (A : Matrix (Fin (k + 1) → I) (Fin (k + 1) → J) ℝ)
    (B : Matrix (Fin (k + 1) → J) (Fin (k + 1) → K) ℝ) (z : I × K) :
    tupleBlock (A * B) z =
      D.combineBlocks (fun r => D.leftBlocks (tupleBlock A) r * D.rightBlocks (tupleBlock B) r) z := by
  let μ := mulLinearMap (A := ℝ)
    (l := Fin k → I) (m := Fin k → J) (n := Fin k → K) ℝ
  have h := D.combineBlocks_eq_tensor_sum μ (tupleBlock A) (tupleBlock B) z
  rw [rectangular_tensor_sum] at h
  rw [tupleBlock_mul]
  exact h.symm

/-- Multiply by repeating the same fixed rectangular rank decomposition at
every level, with tuple-indexed inputs and outputs. -/
def rankProductAtDepth
    (D : CoefficientDecomposition (rectangularCoefficients (I := I) (J := J) (K := K)) R) :
    (k : ℕ) → Matrix (Fin k → I) (Fin k → J) ℝ →
      Matrix (Fin k → J) (Fin k → K) ℝ → Matrix (Fin k → I) (Fin k → K) ℝ
  | 0, A, B => Matrix.of fun i j => A i Fin.elim0 * B Fin.elim0 j
  | k + 1, A, B =>
    let values := fun r => rankProductAtDepth D k
      (D.leftBlocks (tupleBlock A) r) (D.rightBlocks (tupleBlock B) r)
    Matrix.of fun i j => D.combineBlocks values (i 0, j 0) (Fin.tail i) (Fin.tail j)

theorem rankProductAtDepth_correct
    (D : CoefficientDecomposition (rectangularCoefficients (I := I) (J := J) (K := K)) R)
    (k : ℕ) (A : Matrix (Fin k → I) (Fin k → J) ℝ)
    (B : Matrix (Fin k → J) (Fin k → K) ℝ) :
    rankProductAtDepth D k A B = A * B := by
  induction k with
  | zero =>
    ext i j
    simp only [rankProductAtDepth, Matrix.of_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single_of_mem (Fin.elim0 : Fin 0 → J) (Finset.mem_univ _)]
    intro k _ hk
    exact False.elim (hk (Subsingleton.elim _ _))
  | succ k ih =>
    ext i j
    simp only [rankProductAtDepth, Matrix.of_apply]
    simp_rw [ih]
    rw [← tupleBlock_mul_coefficients]
    simp only [tupleBlock, Matrix.submatrix_apply, Fin.cons_self_tail]

end MatrixComplexity.DeltaRule
