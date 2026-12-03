import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite bilinear algorithms

A bilinear algorithm consists of linear forms on the two input spaces and
linear output forms, with one scalar product for each index.  This is the
common algebraic model underlying the tensor-rank reductions used by several
papers in this repository.
-/

noncomputable section

namespace MatrixComplexity
namespace BilinearAlgorithms

variable {K : Type*} [CommSemiring K]

abbrev Mat (m n : ℕ) (K : Type*) := Matrix (Fin m) (Fin n) K

/-- The linear form that reads one matrix entry. -/
def entryForm {m n : ℕ} (i : Fin m) (j : Fin n) :
    Mat m n K →ₗ[K] K where
  toFun := fun A => A i j
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

@[simp] theorem entryForm_apply {m n : ℕ} (i : Fin m) (j : Fin n)
    (A : Mat m n K) : entryForm i j A = A i j := rfl

/-- The matrix multiplication trilinear form, indexed by its scalar products. -/
def matrixProductPairing {m n p : ℕ}
    (A : Mat m n K) (B : Mat n p K) (C : Mat m p K) : K :=
  ∑ t : Fin m × Fin p × Fin n, A t.1 t.2.2 * B t.2.2 t.2.1 * C t.1 t.2.1

/-- The usual three nested-sum presentation of the matrix multiplication form. -/
theorem matrixProductPairing_expanded {m n p : ℕ}
    (A : Mat m n K) (B : Mat n p K) (C : Mat m p K) :
    matrixProductPairing A B C =
      ∑ i : Fin m, ∑ j : Fin p, ∑ k : Fin n, A i k * B k j * C i j := by
  simp [matrixProductPairing, Fintype.sum_prod_type]

/-- The pairing is the Frobenius pairing of `A * B` with the output tensor. -/
theorem matrixProductPairing_eq_matrix_mul_pairing {m n p : ℕ}
    (A : Mat m n K) (B : Mat n p K) (C : Mat m p K) :
    matrixProductPairing A B C = ∑ i, ∑ j, (A * B) i j * C i j := by
  rw [matrixProductPairing_expanded]
  simp only [Matrix.mul_apply, Finset.sum_mul]

@[simp] theorem matrixProductPairing_add_left {m n p : ℕ}
    (A A' : Mat m n K) (B : Mat n p K) (C : Mat m p K) :
    matrixProductPairing (A + A') B C =
      matrixProductPairing A B C + matrixProductPairing A' B C := by
  simp [matrixProductPairing, add_mul, Finset.sum_add_distrib]

@[simp] theorem matrixProductPairing_add_right {m n p : ℕ}
    (A : Mat m n K) (B B' : Mat n p K) (C : Mat m p K) :
    matrixProductPairing A (B + B') C =
      matrixProductPairing A B C + matrixProductPairing A B' C := by
  simp [matrixProductPairing, mul_add, add_mul, Finset.sum_add_distrib]

@[simp] theorem matrixProductPairing_add_output {m n p : ℕ}
    (A : Mat m n K) (B : Mat n p K) (C C' : Mat m p K) :
    matrixProductPairing A B (C + C') =
      matrixProductPairing A B C + matrixProductPairing A B C' := by
  simp [matrixProductPairing, mul_add, Finset.sum_add_distrib]

theorem matrixProductPairing_smul_left {m n p : ℕ} (a : K)
    (A : Mat m n K) (B : Mat n p K) (C : Mat m p K) :
    matrixProductPairing (a • A) B C = a • matrixProductPairing A B C := by
  simp [matrixProductPairing, smul_eq_mul, ← Finset.mul_sum, mul_assoc]

theorem matrixProductPairing_smul_right {m n p : ℕ} (a : K)
    (A : Mat m n K) (B : Mat n p K) (C : Mat m p K) :
    matrixProductPairing A (a • B) C = a • matrixProductPairing A B C := by
  simp [matrixProductPairing, smul_eq_mul, ← Finset.mul_sum,
    mul_left_comm, mul_comm]

theorem matrixProductPairing_smul_output {m n p : ℕ} (a : K)
    (A : Mat m n K) (B : Mat n p K) (C : Mat m p K) :
    matrixProductPairing A B (a • C) = a • matrixProductPairing A B C := by
  simp [matrixProductPairing, smul_eq_mul, ← Finset.mul_sum,
    mul_left_comm, mul_comm]

/-- A decomposition of a trilinear map into a finite set of rank-one terms. -/
structure Decomposition {m n p : ℕ}
    (T : Mat m n K → Mat n p K → Mat m p K → K)
    (ι : Type*) where
  terms : Finset ι
  left : ι → Mat m n K →ₗ[K] K
  right : ι → Mat n p K →ₗ[K] K
  output : ι → Mat m p K →ₗ[K] K
  correct : ∀ A B C,
    T A B C = ∑ t ∈ terms, left t A * right t B * output t C

/-- The tensor rank is at most `r` when a rank-one decomposition uses at most
`r` scalar products. -/
def RankAtMost {m n p : ℕ}
    (T : Mat m n K → Mat n p K → Mat m p K → K) (r : ℕ) : Prop :=
  ∃ (ι : Type) (D : Decomposition T ι), D.terms.card ≤ r

/-- The entrywise algorithm gives one rank-one term for each triple of indices. -/
def matrixProductPairing_decomposition {m n p : ℕ} :
    Decomposition (matrixProductPairing (K := K) (m := m) (n := n) (p := p))
      (Fin m × Fin p × Fin n) := by
  classical
  refine ⟨Finset.univ, ?_, ?_, ?_, ?_⟩
  · intro t
    exact entryForm t.1 t.2.2
  · intro t
    exact entryForm t.2.2 t.2.1
  · intro t
    exact entryForm t.1 t.2.1
  · intro A B C
    simp [matrixProductPairing, entryForm_apply]

/-- The usual cubic scalar-product upper bound for matrix multiplication,
stated as a tensor-rank bound. -/
theorem matrixProductPairing_rankAtMost {m n p : ℕ} :
    RankAtMost (matrixProductPairing (K := K) (m := m) (n := n) (p := p))
      (m * p * n) := by
  refine ⟨Fin m × Fin p × Fin n, matrixProductPairing_decomposition, ?_⟩
  simp [matrixProductPairing_decomposition, Nat.mul_assoc]

end BilinearAlgorithms
end MatrixComplexity
