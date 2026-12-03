import MatrixComplexityLean.Papers
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Exact polynomial attention

This module derives the batch quadratic-kernel readout from the feature-map
identity in `Papers.lean` and rewrites it as a quadratic form in a weighted key
Gram matrix.
-/

noncomputable section

namespace MatrixComplexity
namespace ExactPolynomialAttention

/-- A batch-weighted quadratic-kernel readout is a quadratic form in the
weighted key Gram matrix. This is the algebraic factorization used to reduce
quadratic attention to rectangular matrix products. -/
theorem quadratic_attention_gram_factorization {n N : Nat}
    (q : Fin n → ℝ) (keys : Fin N → Fin n → ℝ) (weights : Fin N → ℝ) :
    (∑ t : Fin N, dotProduct q (keys t) ^ 2 * weights t) =
      ∑ i : Fin n, ∑ j : Fin n,
        q i * q j * (∑ t : Fin N, keys t i * keys t j * weights t) := by
  classical
  calc
    ∑ t : Fin N, dotProduct q (keys t) ^ 2 * weights t =
        ∑ t : Fin N, ∑ i : Fin n, ∑ j : Fin n,
          (q i * keys t i) * (q j * keys t j) * weights t := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [quadratic_kernel_feature_identity]
      unfold quadraticFeatureInner quadraticFeature
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin N,
          (q i * keys t i) * (q j * keys t j) * weights t := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ i : Fin n, ∑ j : Fin n,
          q i * q j * (∑ t : Fin N, keys t i * keys t j * weights t) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      calc
        ∑ t : Fin N, (q i * keys t i) * (q j * keys t j) * weights t =
            ∑ t : Fin N, (q i * q j) * (keys t i * keys t j * weights t) := by
          apply Finset.sum_congr rfl
          intro t ht
          ring
        _ = q i * q j * (∑ t : Fin N, keys t i * keys t j * weights t) := by
          rw [Finset.mul_sum]

end ExactPolynomialAttention
end MatrixComplexity
