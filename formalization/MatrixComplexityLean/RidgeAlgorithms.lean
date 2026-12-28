import MatrixComplexityLean.RidgeDots
import MatrixComplexityLean.RidgeInverseGrowth

/-! # Regular arithmetic circuits for the coefficient vector and nonsingular inversion -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open Matrix ArithmeticFormula

variable {n d s t : ℕ} {ext : Bool} {U : Set (Data X)} {V : Set (Data I)}
  {f : Data X → Data I} {g : Data I → Data J}

def squareWork (n : ℕ) := rectWork n n n
def weightBound (n d : ℕ) :=
  rectWork d n d + d*d + inversionCost d + d*(n*2) + d*(d*2)
def predBound (n d : ℕ) := weightBound n d + (2*d-1)
def invBound (n : ℕ) := squareWork n + inversionCost n + squareWork n
def solBound (n : ℕ) := invBound n + (2*n^2-n)

theorem product_work (m p n : ℕ) :
    DF (matrixMap (Fin m) (Fin p) (Fin n)) (rectWork m p n) :=
  (rectWork_spec _ _ _).get (by simp) (by simp) (by simp)

theorem gram_work (n d : ℕ) :
    DF (fun x : Data (ResponseIn n d) => pack (gram (left x))) (rectWork d n d + d*d) := by
  let w : ProductIn (Fin d) (Fin n) (Fin d) → ResponseIn n d :=
    Sum.elim (fun p => .inl p.swap) Sum.inl
  have hm := (read true univ w).thenDo (product_work d n d)
  have hh := hm.thenDo (df_translate (pack (-(1:Sq d ℝ))))
  rw [zero_add,Fintype.card_prod,Fintype.card_fin] at hh
  apply hh.congr
  intro x i
  change ((left x)ᵀ * left x) i.1 i.2 - (-(1:Sq d ℝ)) i.1 i.2 = _
  simp only [pack,gram,Matrix.add_apply,Matrix.neg_apply,sub_neg_eq_add,add_comm]

theorem weights_work (n d : ℕ) : AC univ (weights (n:=n) (d:=d)) (weightBound n d) := by
  have h := (Budget.of_df (gram_work n d) univ).compOn (ac_positive d)
    (fun x _ => pos_gram (left x))
  have hy := df_dot (fun (i : Fin d) (j : Fin n) => (Sum.inl (j,i) : ResponseIn n d))
    (fun _ j => Sum.inr j)
  rw [Fintype.card_fin,Fintype.card_fin] at hy
  have hp := (h.pair (Budget.of_df hy univ)).thenDF
    (df_dot (fun (i j : Fin d) => Sum.inl (i,j)) (fun _ j => Sum.inr j))
  rw [Fintype.card_fin] at hp
  exact hp

theorem prediction_work (n d : ℕ) : AC univ (prediction (n:=n) (d:=d)) (predBound n d) :=
  prediction_of_weights (ext:=false) (weights_work n d)

theorem fixed_work (i : Fin n) (j : Fin d) : AC univ (fixed i j) (predBound n d) :=
  fixed_of_prediction (ext:=false) i j (prediction_work n d)

theorem invert_convert (A : Sq n ℝ) (ha : IsUnit A.det) :
    (Aᵀ*A).PosDef ∧ (Aᵀ*A)⁻¹ * Aᵀ = A⁻¹ := by
  constructor
  · have h := (PosDef.one (n:=Fin n) (R:=ℝ)).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr ha))
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  · rw [Matrix.mul_inv_rev,Matrix.nonsing_inv_mul_cancel_right]
    rwa [Matrix.det_transpose]

theorem inversion_work (n : ℕ) : AC (fullRank n) inversion (invBound n) := by
  let w : ProductIn (Fin n) (Fin n) (Fin n) → IJ n n :=
    Sum.elim Prod.swap id
  have hm := (read true univ w).thenDo (product_work n n n)
  rw [zero_add] at hm
  have hh := (Budget.of_df hm (fullRank n)).compOn (ac_positive n)
    (fun x hx => (invert_convert (matrixOf x) hx).1)
  have hp := (hh.keepInputs.view (Sum.elim Sum.inr (Sum.inl ∘ Prod.swap) :
    ProductIn (Fin n) (Fin n) (Fin n) → IJ n n ⊕ IJ n n)).thenDF (product_work n n n)
  apply hp.congrOn
  intro x hx i
  exact congrArg (fun A : Sq n ℝ => A i.1 i.2) (invert_convert (matrixOf x) hx).2

theorem solve_work (n : ℕ) : AC (solveDomain n) solve (solBound n) :=
  solve_of_inversion (ext:=false) (inversion_work n)

theorem first_work (i : Fin n) : AC (fullRank n) (firstSolve i) (solBound n) :=
  first_of_solve (ext:=false) i (solve_work n)

theorem square_work (n : ℕ) : AC univ (matrixMap (Fin n) (Fin n) (Fin n)) (squareWork n) :=
  Budget.of_df (product_work _ _ _) _

end MatrixComplexity.RidgePrediction
