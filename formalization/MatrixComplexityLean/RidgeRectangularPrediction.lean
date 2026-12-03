import MatrixComplexityLean.RidgeRectangularGram
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Ridge prediction on the rectangular complex design

The off-diagonal blocks of the regularized Gram matrix give a direct
formula for the fitted coefficient at the selected query coordinate.
-/

namespace MatrixComplexity.RidgePrediction

open scoped Matrix

theorem inverse_offDiagonalBlocks {K I : Type*} [CommRing K] [Fintype I]
    [DecidableEq I] (W : Matrix I I K) (hW : IsUnit W.det) :
    (Matrix.fromBlocks 0 W Wᵀ 0)⁻¹ =
      Matrix.fromBlocks 0 (Wᵀ)⁻¹ W⁻¹ 0 := by
  have hWt : IsUnit Wᵀ.det := by simpa only [Matrix.det_transpose] using hW
  apply Matrix.inv_eq_left_inv
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.nonsing_inv_mul _ hW,
    Matrix.nonsing_inv_mul _ hWt, zero_add, add_zero, Matrix.fromBlocks_one]

/-- Taking response coordinate `(inl j)` in the final imaginary block and
query coordinate `(inr i)` extracts `I * (Z - U * V)⁻¹ i j`. -/
theorem rectangularRidgeDesign_prediction {k r : ℕ}
    (U : Matrix (Fin r) (Fin k) ℂ) (V : Matrix (Fin k) (Fin r) ℂ)
    (Z : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r)
    (h : IsUnit (Z - U * V).det) :
    let X := rectangularRidgeDesign U V Z
    (((1 + Xᵀ * X)⁻¹) *ᵥ (Xᵀ *ᵥ Pi.single (Sum.inr (Sum.inl j)) 1)) (Sum.inr i) =
      Complex.I * (Z - U * V)⁻¹ i j := by
  dsimp only
  rw [rectangularRidgeDesign_gram, inverse_offDiagonalBlocks _ h,
    rectangularRidgeDesign_transpose_mulVec_response, Matrix.mulVec_smul, Matrix.mulVec_single_one]
  simp only [Pi.smul_apply, Matrix.col_apply, Matrix.fromBlocks_apply₂₁, smul_eq_mul]

private theorem inverse_padded_offDiagonalBlocks {I E : Type*}
    [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    (W : Matrix I I ℂ) (hW : IsUnit W.det) :
    (Matrix.fromBlocks (Matrix.fromBlocks 0 W Wᵀ 0) 0 0 (1 : Matrix E E ℂ))⁻¹ =
      Matrix.fromBlocks (Matrix.fromBlocks 0 (Wᵀ)⁻¹ W⁻¹ 0) 0 0 1 := by
  have hWt : IsUnit Wᵀ.det := by simpa only [Matrix.det_transpose] using hW
  apply Matrix.inv_eq_left_inv
  simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
    Matrix.nonsing_inv_mul _ hW, Matrix.nonsing_inv_mul _ hWt, Matrix.one_mul,
    zero_add, add_zero, Matrix.fromBlocks_one]

private theorem rectangularRidgeDesignFin_response {k r n d : ℕ}
    (hn : 2 * k + 4 * r ≤ n) (hd : 2 * r ≤ d)
    (U : Matrix (Fin r) (Fin k) ℂ) (V : Matrix (Fin k) (Fin r) ℂ)
    (Z : Matrix (Fin r) (Fin r) ℂ) (j : Fin r) :
    (rectangularRidgeDesignFin hn hd U V Z)ᵀ *ᵥ
        Pi.single (ridgeRowIndex hn (Sum.inl (Sum.inr (Sum.inl j)))) 1 =
      Complex.I • Pi.single (ridgeColumnIndex hd (Sum.inl (Sum.inl j))) 1 := by
  rw [Matrix.mulVec_single_one]
  funext a
  obtain ⟨c, rfl⟩ := (ridgeColumnIndex hd).surjective a
  cases c <;>
    simp [Matrix.col_apply, Matrix.transpose_apply, rectangularRidgeDesignFin, ridgePadMatrix,
      rectangularRidgeDesign, Matrix.one_apply, Pi.single_apply, smul_eq_mul, mul_ite, eq_comm]

/-- The corresponding coefficient of the full `n × d` design is the same
inverse entry, with the response and query at their original indices. -/
theorem rectangularRidgeDesignFin_prediction {k r n d : ℕ}
    (hn : 2 * k + 4 * r ≤ n) (hd : 2 * r ≤ d)
    (U : Matrix (Fin r) (Fin k) ℂ) (V : Matrix (Fin k) (Fin r) ℂ)
    (Z : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) (h : IsUnit (Z - U * V).det) :
    let X := rectangularRidgeDesignFin hn hd U V Z
    (((1 + Xᵀ * X)⁻¹) *ᵥ (Xᵀ *ᵥ Pi.single
        (ridgeRowIndex hn (Sum.inl (Sum.inr (Sum.inl j)))) 1))
        (ridgeColumnIndex hd (Sum.inl (Sum.inr i))) = Complex.I * (Z - U * V)⁻¹ i j := by
  dsimp only
  rw [rectangularRidgeDesignFin_response, Matrix.mulVec_smul, Matrix.mulVec_single_one,
    rectangularRidgeDesignFin_gram, Matrix.inv_reindex, inverse_padded_offDiagonalBlocks _ h]
  simp only [Pi.smul_apply, Matrix.col_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, smul_eq_mul]

end MatrixComplexity.RidgePrediction
