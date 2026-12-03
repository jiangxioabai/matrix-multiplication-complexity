import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The rectangular ridge design

Theorem 4.6 of *A Single Ridge Regression Prediction Is as Hard as Matrix
Multiplication* uses two paired groups of rows and a final imaginary identity
block. Ordinary transpose makes their Gram matrix encode `Z - U * V`.
-/

namespace MatrixComplexity.RidgePrediction

open scoped Matrix

abbrev RidgeDesignColumns (r : ℕ) := Fin r ⊕ Fin r
abbrev RidgeDesignGroup (k r : ℕ) := Fin k ⊕ Fin r
abbrev RidgeDesignRows (k r : ℕ) :=
  (RidgeDesignGroup k r ⊕ RidgeDesignGroup k r) ⊕ RidgeDesignColumns r

/-- The first block column before pairing. -/
def ridgeDesignLeft {K : Type*} [CommRing K] {k r : ℕ} (U : Matrix (Fin r) (Fin k) K) :
    Matrix (RidgeDesignGroup k r) (Fin r) K :=
  Matrix.fromRows Uᵀ 1

/-- The second block column before pairing. -/
def ridgeDesignRight {K : Type*} [CommRing K] {k r : ℕ}
    (V : Matrix (Fin k) (Fin r) K) (Z : Matrix (Fin r) (Fin r) K) :
    Matrix (RidgeDesignGroup k r) (Fin r) K :=
  Matrix.fromRows (-V) Z

theorem ridgeDesignLeft_transpose_mul_right {K : Type*} [CommRing K] {k r : ℕ}
    (U : Matrix (Fin r) (Fin k) K) (V : Matrix (Fin k) (Fin r) K)
    (Z : Matrix (Fin r) (Fin r) K) :
    (ridgeDesignLeft U)ᵀ * ridgeDesignRight V Z = Z - U * V := by
  simp only [ridgeDesignLeft, ridgeDesignRight, Matrix.transpose_fromRows,
    Matrix.fromCols_mul_fromRows, Matrix.transpose_transpose, Matrix.transpose_one,
    Matrix.one_mul, Matrix.mul_neg, sub_eq_add_neg]
  exact add_comm _ _

/-- The two paired row groups use opposite signs for the second column block. -/
def ridgePairedRows {K R C : Type*} [CommRing K] (t s : K)
    (A B : Matrix R C K) : Matrix (R ⊕ R) (C ⊕ C) K :=
  Matrix.fromBlocks (t • A) (t • B) ((s * t) • A) ((-(s * t)) • B)

private theorem scaled_transpose_mul {K R C D : Type*} [CommRing K] [Fintype R]
    (a b : K) (A : Matrix R C K) (B : Matrix R D K) :
    (a • A)ᵀ * (b • B) = (a * b) • (Aᵀ * B) := by
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- The quadratic contributions along each diagonal block cancel, and the
two contributions to each cross block add. -/
theorem ridgePairedRows_gram {K R C : Type*} [CommRing K] [Fintype R]
    (t s : K) (ht : t * t + t * t = 1) (hs : s * s = -1)
    (A B : Matrix R C K) :
    (ridgePairedRows t s A B)ᵀ * ridgePairedRows t s A B =
      Matrix.fromBlocks 0 (Aᵀ * B) (Bᵀ * A) 0 := by
  have hsq : (s * t) * (s * t) = -(t * t) := by
    calc
      (s * t) * (s * t) = (s * s) * (t * t) := by ring
      _ = -(t * t) := by rw [hs, neg_one_mul]
  rw [ridgePairedRows, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [scaled_transpose_mul, ← add_smul, mul_neg, neg_mul, neg_neg, hsq,
    add_neg_cancel, ht, zero_smul, one_smul]

/-- Real reciprocal square root, regarded as a complex scalar. -/
noncomputable def ridgeHalfScale : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ)

theorem ridgeHalfScale_twice_square :
    ridgeHalfScale * ridgeHalfScale + ridgeHalfScale * ridgeHalfScale = 1 := by
  have hs : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hsq : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : ((1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2)) +
      ((1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2)) = 1 := by
    field_simp [hs]
    all_goals nlinarith
  unfold ridgeHalfScale
  exact_mod_cast hr

/-- The design on its active columns, with the last group of rows equal to
the imaginary unit times the identity. -/
noncomputable def rectangularRidgeDesign {k r : ℕ}
    (U : Matrix (Fin r) (Fin k) ℂ) (V : Matrix (Fin k) (Fin r) ℂ)
    (Z : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (RidgeDesignRows k r) (RidgeDesignColumns r) ℂ :=
  Matrix.fromRows (ridgePairedRows ridgeHalfScale Complex.I
    (ridgeDesignLeft U) (ridgeDesignRight V Z)) (Complex.I • 1)

/-- Selecting a row in the imaginary identity block yields the corresponding
active column coordinate multiplied by `i`. -/
theorem rectangularRidgeDesign_transpose_mulVec_response {k r : ℕ}
    (U : Matrix (Fin r) (Fin k) ℂ) (V : Matrix (Fin k) (Fin r) ℂ)
    (Z : Matrix (Fin r) (Fin r) ℂ) (j : RidgeDesignColumns r) :
    (rectangularRidgeDesign U V Z)ᵀ *ᵥ Pi.single (Sum.inr j) 1 =
      Complex.I • Pi.single j 1 := by
  rw [Matrix.mulVec_single_one]
  funext c
  simp [Matrix.col_apply, Matrix.transpose_apply, rectangularRidgeDesign,
    Matrix.one_apply, Pi.single_apply, smul_eq_mul, mul_ite, eq_comm]

/-- On the active columns, adding the identity to the Gram matrix leaves
only the two blocks `Z - U * V` and its transpose. -/
theorem rectangularRidgeDesign_gram {k r : ℕ}
    (U : Matrix (Fin r) (Fin k) ℂ) (V : Matrix (Fin k) (Fin r) ℂ)
    (Z : Matrix (Fin r) (Fin r) ℂ) :
    1 + (rectangularRidgeDesign U V Z)ᵀ * rectangularRidgeDesign U V Z =
      Matrix.fromBlocks 0 (Z - U * V) (Z - U * V)ᵀ 0 := by
  have hcross := ridgeDesignLeft_transpose_mul_right U V Z
  have hcross' : (ridgeDesignRight V Z)ᵀ * ridgeDesignLeft U = (Z - U * V)ᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
      congrArg Matrix.transpose hcross
  simp only [rectangularRidgeDesign, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]
  rw [ridgePairedRows_gram _ _ ridgeHalfScale_twice_square Complex.I_mul_I,
    hcross, hcross', scaled_transpose_mul, Matrix.transpose_one, Matrix.one_mul,
    Complex.I_mul_I, neg_one_smul]
  abel

/-- Zero padding with separate index types for unused rows and columns. -/
def ridgePadMatrix {K R C ExtraRows ExtraCols : Type*} [Zero K] (X : Matrix R C K) :
    Matrix (R ⊕ ExtraRows) (C ⊕ ExtraCols) K :=
  Matrix.fromBlocks X 0 0 0

/-- Unused columns contribute an identity block to the regularized Gram matrix. -/
theorem ridgePadMatrix_gram {K R C ExtraRows ExtraCols : Type*} [CommRing K]
    [Fintype R] [Fintype ExtraRows] [DecidableEq C] [DecidableEq ExtraCols] (X : Matrix R C K) :
    1 + (ridgePadMatrix (ExtraRows := ExtraRows) (ExtraCols := ExtraCols) X)ᵀ * ridgePadMatrix X =
      Matrix.fromBlocks (1 + Xᵀ * X) 0 0 (1 : Matrix ExtraCols ExtraCols K) := by
  simp only [ridgePadMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
  simp

private def ridgeActiveColumnIndex (r : ℕ) : RidgeDesignColumns r ≃ Fin (2 * r) :=
  finSumFinEquiv.trans (finCongr (by omega))

private def ridgeActiveRowIndex (k r : ℕ) : RidgeDesignRows k r ≃ Fin (2 * k + 4 * r) :=
  let group : RidgeDesignGroup k r ≃ Fin (k + r) := finSumFinEquiv
  let paired : RidgeDesignGroup k r ⊕ RidgeDesignGroup k r ≃ Fin ((k + r) + (k + r)) :=
    (Equiv.sumCongr group group).trans finSumFinEquiv
  (Equiv.sumCongr paired (ridgeActiveColumnIndex r)).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- Number the active rows in their displayed order, followed by unused rows. -/
def ridgeRowIndex {k r n : ℕ} (hn : 2 * k + 4 * r ≤ n) :
    (RidgeDesignRows k r ⊕ Fin (n - (2 * k + 4 * r))) ≃ Fin n :=
  (Equiv.sumCongr (ridgeActiveRowIndex k r) (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- Number the columns from the two active blocks before the unused ones. -/
def ridgeColumnIndex {r d : ℕ} (hd : 2 * r ≤ d) :
    (RidgeDesignColumns r ⊕ Fin (d - 2 * r)) ≃ Fin d :=
  (Equiv.sumCongr (ridgeActiveColumnIndex r) (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- The response coordinate in (4) is the first row of the imaginary
identity block. Here the index starts at zero. -/
theorem ridgeRowIndex_response {k r n : ℕ} (hn : 2 * k + 4 * r ≤ n) (hr : 0 < r) :
    (ridgeRowIndex hn (Sum.inl (Sum.inr (Sum.inl ⟨0, hr⟩)))).val = 2 * (k + r) := by
  simp [ridgeRowIndex, ridgeActiveRowIndex, ridgeActiveColumnIndex, two_mul]

/-- The query coordinate in (4) is the first column of the second active block. -/
theorem ridgeColumnIndex_query {r d : ℕ} (hd : 2 * r ≤ d) (hr : 0 < r) :
    (ridgeColumnIndex hd (Sum.inl (Sum.inr ⟨0, hr⟩))).val = r := by
  simp [ridgeColumnIndex, ridgeActiveColumnIndex]

/-- The padded design in the paper's original `n × d` dimensions. -/
noncomputable def rectangularRidgeDesignFin {k r n d : ℕ}
    (hn : 2 * k + 4 * r ≤ n) (hd : 2 * r ≤ d)
    (U : Matrix (Fin r) (Fin k) ℂ) (V : Matrix (Fin k) (Fin r) ℂ)
    (Z : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin n) (Fin d) ℂ :=
  Matrix.reindex (ridgeRowIndex hn) (ridgeColumnIndex hd) (ridgePadMatrix (rectangularRidgeDesign U V Z))

private theorem reindex_gram {K R R' C C' : Type*} [CommRing K] [Fintype R] [Fintype R']
    [DecidableEq C] [DecidableEq C'] (e : R ≃ R') (f : C ≃ C') (X : Matrix R C K) :
    1 + (Matrix.reindex e f X)ᵀ * Matrix.reindex e f X = Matrix.reindex f f (1 + Xᵀ * X) := by
  simp only [Matrix.reindex_apply, Matrix.transpose_submatrix]
  rw [Matrix.submatrix_mul_equiv Xᵀ X f.symm e.symm f.symm]
  change 1 + (Xᵀ * X).submatrix f.symm f.symm =
    (1 : Matrix C C K).submatrix f.symm f.symm + (Xᵀ * X).submatrix f.symm f.symm
  rw [Matrix.submatrix_one_equiv f.symm]

/-- The full regularized Gram identity, including the unused columns. -/
theorem rectangularRidgeDesignFin_gram {k r n d : ℕ}
    (hn : 2 * k + 4 * r ≤ n) (hd : 2 * r ≤ d)
    (U : Matrix (Fin r) (Fin k) ℂ) (V : Matrix (Fin k) (Fin r) ℂ)
    (Z : Matrix (Fin r) (Fin r) ℂ) :
    1 + (rectangularRidgeDesignFin hn hd U V Z)ᵀ * rectangularRidgeDesignFin hn hd U V Z =
      Matrix.reindex (ridgeColumnIndex hd) (ridgeColumnIndex hd)
        (Matrix.fromBlocks (Matrix.fromBlocks 0 (Z - U * V) (Z - U * V)ᵀ 0) 0 0 1) := by
  unfold rectangularRidgeDesignFin
  rw [reindex_gram, ridgePadMatrix_gram, rectangularRidgeDesign_gram]

/-- With the paper's choices `k = ⌊n/4⌋` and `r = 2⌊d/16⌋`, the active
rows and columns fit inside the design. -/
theorem rectangularRidgeDesign_capacity {n d : ℕ} (hnd : d ≤ n) :
    2 * (n / 4) + 4 * (2 * (d / 16)) ≤ n ∧ 2 * (2 * (d / 16)) ≤ d := by
  omega

end MatrixComplexity.RidgePrediction
