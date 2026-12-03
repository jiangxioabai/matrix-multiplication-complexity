import MatrixComplexityLean.DeltaBlockBatching
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Executing a rank decomposition on matrix blocks

Linear forms in a coefficient decomposition can take values in matrix
spaces. Each rank term then uses one smaller rectangular product, and
the output linear forms reconstruct the larger product block by block.
-/

noncomputable section

namespace MatrixComplexity.DeltaRule

open scoped BigOperators

namespace CoefficientDecomposition

variable {X Y Z R U V W : Type*}
  [Fintype X] [Fintype Y] [Fintype R]
  [AddCommMonoid U] [Module ℝ U] [AddCommMonoid V] [Module ℝ V]
  [AddCommMonoid W] [Module ℝ W]
  {T : X → Y → Z → ℝ}

def leftBlocks (D : CoefficientDecomposition T R) (A : X → U) (r : R) : U :=
  ∑ x, D.left r x • A x

def rightBlocks (D : CoefficientDecomposition T R) (B : Y → V) (r : R) : V :=
  ∑ y, D.right r y • B y

def combineBlocks (D : CoefficientDecomposition T R) (values : R → W) (z : Z) : W :=
  ∑ r, D.output r z • values r

/-- Bilinearity extends the coefficient identity from scalar arguments to
linear combinations of blocks. -/
theorem combineBlocks_eq_tensor_sum (D : CoefficientDecomposition T R)
    (μ : U →ₗ[ℝ] V →ₗ[ℝ] W) (A : X → U) (B : Y → V) (z : Z) :
    D.combineBlocks (fun r => μ (D.leftBlocks A r) (D.rightBlocks B r)) z =
      ∑ x, ∑ y, T x y z • μ (A x) (B y) := by
  let term (r : R) (x : X) (y : Y) :=
    (D.left r x * D.right r y * D.output r z) • μ (A x) (B y)
  have expand (r : R) : D.output r z • μ (D.leftBlocks A r) (D.rightBlocks B r) =
      ∑ x, ∑ y, term r x y := by
    simp only [leftBlocks, rightBlocks, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    change (D.output r z * (D.right r y * D.left r x)) • μ (A x) (B y) =
      (D.left r x * D.right r y * D.output r z) • μ (A x) (B y)
    rw [mul_comm (D.right r y), mul_comm (D.output r z)]
  calc
    _ = ∑ r, ∑ x, ∑ y, term r x y :=
      Finset.sum_congr rfl (fun r _ => expand r)
    _ = ∑ x, ∑ y, ∑ r, term r x y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      simp only [term, ← Finset.sum_smul, ← D.computes]

end CoefficientDecomposition

section Rectangular

variable {I J K U V W : Type*}
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [AddCommMonoid U] [Module ℝ U] [AddCommMonoid V] [Module ℝ V]
  [AddCommMonoid W] [Module ℝ W]

/-- Only the matching inner block contributes for a fixed output block. -/
theorem rectangular_tensor_sum (μ : U →ₗ[ℝ] V →ₗ[ℝ] W)
    (A : I × J → U) (B : J × K → V) (z : I × K) :
    (∑ x : I × J, ∑ y : J × K, rectangularCoefficients x y z • μ (A x) (B y)) =
      ∑ j, μ (A (z.1, j)) (B (j, z.2)) := by
  have hrow (i : I) (j : J) :
      (∑ y : J × K, rectangularCoefficients (i, j) y z • μ (A (i, j)) (B y)) =
        if i = z.1 then μ (A (i, j)) (B (j, z.2)) else 0 := by
    by_cases hi : i = z.1
    · rw [ite_eq_left hi, Finset.sum_eq_single (j, z.2)]
      · simp [rectangularCoefficients, hi]
      · intro y _ hy
        have hneq : ¬ (j = y.1 ∧ y.2 = z.2) := by
          intro h
          exact hy (Prod.ext h.1.symm h.2)
        simp [rectangularCoefficients, hi, hneq]
      · simp
    · simp [rectangularCoefficients, hi]
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  rw [Finset.sum_eq_single z.1]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

end Rectangular

/-- Extract a block using the same coordinate order as the rank
decomposition of the large tensor. -/
def rectangularBlock {l m l' m' : ℕ}
    (A : Matrix (Fin (l * l')) (Fin (m * m')) ℝ) (z : Fin l × Fin m) :
    Matrix (Fin l') (Fin m') ℝ :=
  A.submatrix (fun i => finProdFinEquiv (z.1, i)) (fun j => finProdFinEquiv (z.2, j))

theorem rectangularBlock_mul {l m n l' m' n' : ℕ}
    (A : Matrix (Fin (l * l')) (Fin (m * m')) ℝ)
    (B : Matrix (Fin (m * m')) (Fin (n * n')) ℝ) (z : Fin l × Fin n) :
    rectangularBlock (l' := l') (m' := n') (A * B) z =
      ∑ j : Fin m, rectangularBlock (l' := l') (m' := m') A (z.1, j) *
        rectangularBlock (l' := m') (m' := n') B (j, z.2) := by
  ext i k
  simp only [rectangularBlock, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.sum_apply]
  exact ((finProdFinEquiv (m := m) (n := m')).sum_comp _).symm.trans (Fintype.sum_prod_type _)

/-- The rank terms compute the full product block by block. Applying the
same construction recursively is the multiplication algorithm of Fact 2.1. -/
theorem rectangularBlock_mul_eq_rankProducts {l m n l' m' n' r : ℕ}
    (D : CoefficientDecomposition
      (rectangularCoefficients (I := Fin l) (J := Fin m) (K := Fin n)) (Fin r))
    (A : Matrix (Fin (l * l')) (Fin (m * m')) ℝ)
    (B : Matrix (Fin (m * m')) (Fin (n * n')) ℝ) (z : Fin l × Fin n) :
    rectangularBlock (l' := l') (m' := n') (A * B) z =
      D.combineBlocks (fun t =>
        D.leftBlocks (rectangularBlock (l' := l') (m' := m') A) t *
          D.rightBlocks (rectangularBlock (l' := m') (m' := n') B) t) z := by
  let μ := mulLinearMap (A := ℝ) (l := Fin l') (m := Fin m') (n := Fin n') ℝ
  have h := D.combineBlocks_eq_tensor_sum μ
    (rectangularBlock (l' := l') (m' := m') A)
    (rectangularBlock (l' := m') (m' := n') B) z
  rw [rectangular_tensor_sum] at h
  rw [rectangularBlock_mul]
  exact h.symm

end MatrixComplexity.DeltaRule
