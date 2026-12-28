import MatrixComplexityLean.RidgeRectangularPrediction
import MatrixComplexityLean.RidgeDictionary

/-! # Evaluating the padded complex design over an extension field -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]


variable {r k n d : ℕ} [Algebra ℂ K]

abbrev Sq (r : ℕ) (K : Type) := Matrix (Fin r) (Fin r) K
abbrev Design (n d : ℕ) (K : Type) := Matrix (Fin n) (Fin d) K

def gram {F : Type} [Field F] (X : Design n d F) : Sq d F := 1 + Xᵀ * X
def predictor {F : Type} [Field F] (X : Design n d F) : Design d n F := (gram X)⁻¹ * Xᵀ

variable (hn : 2*k + 4*r ≤ n) (hd : 2*r ≤ d) (U : Design r k K)
  (V : Design k r K) (W : Sq r K)

def response (i : Fin r) : Fin n := ridgeRowIndex hn (.inl (.inr (.inl i)))
def query (i : Fin r) : Fin d := ridgeColumnIndex hd (.inl (.inr i))

def active : Matrix (RidgeDesignRows k r) (RidgeDesignColumns r) K :=
  Matrix.fromRows (ridgePairedRows (algebraMap ℂ K ridgeHalfScale) (algebraMap ℂ K Complex.I)
    (ridgeDesignLeft U) (ridgeDesignRight V (U * V + W))) ((algebraMap ℂ K Complex.I) • 1)

def designWithPole : Design n d K :=
  Matrix.reindex (ridgeRowIndex hn) (ridgeColumnIndex hd) (ridgePadMatrix (active U V W))

theorem active_gram : 1 + (active U V W)ᵀ * active U V W =
    Matrix.fromBlocks 0 W Wᵀ 0 := by
  have hs := congrArg (algebraMap ℂ K) Complex.I_mul_I
  have ht := congrArg (algebraMap ℂ K) ridgeHalfScale_twice_square
  simp only [map_mul,map_neg,map_one,map_add] at hs ht
  have hc : (ridgeDesignLeft U)ᵀ * ridgeDesignRight V (U * V + W) = W := by
    rw [ridgeDesignLeft_transpose_mul_right,add_sub_cancel_left]
  have hc' := congrArg Matrix.transpose hc
  rw [Matrix.transpose_mul,Matrix.transpose_transpose] at hc'
  simp only [active, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]
  rw [ridgePairedRows_gram _ _ ht hs,hc,hc',Matrix.transpose_smul,Matrix.transpose_one,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,hs,Matrix.one_mul,neg_one_smul]
  abel

theorem design_gram : gram (designWithPole hn hd U V W) =
    Matrix.reindex (ridgeColumnIndex hd) (ridgeColumnIndex hd)
      (Matrix.fromBlocks (Matrix.fromBlocks 0 W Wᵀ 0) 0 0 1) := by
  have h (A : Matrix (RidgeDesignRows k r ⊕ Fin (n-(2*k+4*r)))
      (RidgeDesignColumns r ⊕ Fin (d-2*r)) K) :
      gram (Matrix.reindex (ridgeRowIndex hn) (ridgeColumnIndex hd) A) =
        Matrix.reindex (ridgeColumnIndex hd) (ridgeColumnIndex hd) (1 + Aᵀ * A) := by
    let f := ridgeColumnIndex hd
    let e := ridgeRowIndex hn
    simp only [gram,Matrix.reindex_apply,Matrix.transpose_submatrix]
    rw [Matrix.submatrix_mul_equiv Aᵀ A f.symm e.symm f.symm]
    change 1 + (Aᵀ * A).submatrix f.symm f.symm =
      (1 : Matrix _ _ K).submatrix f.symm f.symm + (Aᵀ * A).submatrix f.symm f.symm
    rw [Matrix.submatrix_one_equiv f.symm]
  rw [designWithPole,h,ridgePadMatrix_gram,active_gram]

theorem design_pole (hW : IsUnit W.det) (o : Fin r) :
    IsUnit (gram (designWithPole hn hd U V W)).det ∧
    predictor (designWithPole hn hd U V W) (query hd o) (response hn o) =
      algebraMap ℂ K Complex.I * W⁻¹ o o := by
  let A := Matrix.fromBlocks (Matrix.fromBlocks 0 W Wᵀ 0) 0 0 (1 : Sq (d-2*r) K)
  let B := Matrix.fromBlocks (Matrix.fromBlocks 0 (Wᵀ)⁻¹ W⁻¹ 0) 0 0 (1 : Sq (d-2*r) K)
  have ht : IsUnit Wᵀ.det := by rw [Matrix.det_transpose]; exact hW
  have hm : B * A = 1 := by
    simp only [A,B,Matrix.fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,
      Matrix.nonsing_inv_mul _ hW,Matrix.nonsing_inv_mul _ ht,Matrix.one_mul,
      zero_add,add_zero,Matrix.fromBlocks_one]
  have hrow (l : Fin d) : (designWithPole hn hd U V W)ᵀ l (response hn o) =
      if l = ridgeColumnIndex hd (.inl (.inl o)) then algebraMap ℂ K Complex.I else 0 := by
    obtain ⟨c,rfl⟩ := (ridgeColumnIndex hd).surjective l
    cases c <;> simp [designWithPole,response,ridgePadMatrix,active,Matrix.one_apply,
      Matrix.transpose_apply,smul_eq_mul,mul_ite,eq_comm] <;> simp [Algebra.smul_def]
  constructor
  · rw [design_gram,Matrix.det_reindex_self]
    exact Matrix.isUnit_det_of_left_inverse hm
  · rw [predictor,Matrix.mul_apply,design_gram,Matrix.inv_reindex,Matrix.inv_eq_left_inv hm]
    simp only [hrow]
    simp [mul_ite,B,query,mul_comm]

theorem design_lift (P : K → Prop) (scalar : ∀ c, P (algebraMap ℂ K c))
    (neg : ∀ x, P x → P (-x)) (scale : ∀ c x, P x → P (algebraMap ℂ K c * x))
    (hu : ∀ i j, P (U i j)) (hv : ∀ i j, P (V i j))
    (hz : ∀ i j, P ((U * V + W) i j)) (i : Fin n) (j : Fin d) :
    P (designWithPole hn hd U V W i j) := by
  have h0 : P 0 := by simpa using scalar 0
  have h1 : P 1 := by simpa using scalar 1
  have hi {R : Type} [DecidableEq R] (i j : R) : P ((1 : Matrix R R K) i j) := by
    rw [Matrix.one_apply]; split <;> assumption
  have hl (i) (j) : P (ridgeDesignLeft U i j) := by
    cases i with
    | inl _ => exact hu _ _
    | inr _ => exact hi _ _
  have hr (i) (j) : P (ridgeDesignRight V (U*V+W) i j) := by
    cases i with
    | inl _ => exact neg _ (hv _ _)
    | inr _ => exact hz _ _
  obtain ⟨a,rfl⟩ := (ridgeRowIndex hn).surjective i
  obtain ⟨b,rfl⟩ := (ridgeColumnIndex hd).surjective j
  simp only [designWithPole,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rcases a with (a|a) | a
  · rcases b with (b|b)|b <;> cases a <;>
      simp only [ridgePadMatrix,active,ridgePairedRows,Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
        Matrix.fromRows_apply_inl,Matrix.smul_apply,smul_eq_mul,← map_mul,← map_neg,
        Matrix.zero_apply] <;>
      first | exact h0 | exact scale _ _ (hl _ _) | exact scale _ _ (hr _ _)
  · cases b with
    | inl _ => exact scale _ _ (hi _ _)
    | inr _ => exact h0
  · cases b <;> exact h0

end MatrixComplexity.RidgePrediction
