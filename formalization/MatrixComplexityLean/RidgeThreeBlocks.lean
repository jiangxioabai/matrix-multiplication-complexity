import MatrixComplexityLean.RidgeAlgorithms

/-! # Multiplication as a view of a three-block nonsingular inverse -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open Matrix ArithmeticFormula

variable {n d s t : ℕ} {ext : Bool} {U : Set (Data X)} {V : Set (Data I)}
  {f : Data X → Data I} {g : Data I → Data J}

abbrev PairIn (n : ℕ) := ProductIn (Fin n) (Fin n) (Fin n)
abbrev Three (n : ℕ) := Fin n ⊕ Fin n ⊕ Fin n

def triple (n : ℕ) : Three n ≃ Fin (3*n) :=
  Fintype.equivOfCardEq (by simp [Three]; omega)

def three (A B : Sq n ℝ) : Matrix (Three n) (Three n) ℝ :=
  fromBlocks 1 (fromCols A 0) 0 (fromBlocks 1 B 0 1)

def threeInv (A B : Sq n ℝ) : Matrix (Three n) (Three n) ℝ :=
  fromBlocks 1 (fromCols (-A) (A*B)) 0 (fromBlocks 1 (-B) 0 1)

theorem three_mul (A B : Sq n ℝ) : three A B * threeInv A B = 1 := by
  have hf : fromCols (-A) (A*B) + fromCols A (-(A*B)) = 0 := by
    ext i j; cases j <;> simp
  simp [three,threeInv,Matrix.fromBlocks_multiply,Matrix.fromCols_mul_fromBlocks,
    hf,Matrix.fromBlocks_one]

def pairA (x : Data (PairIn n)) : Sq n ℝ := Matrix.of fun i j => x (.inl (i,j))
def pairB (x : Data (PairIn n)) : Sq n ℝ := Matrix.of fun i j => x (.inr (i,j))

def triang (x : Data (PairIn n)) : Data (IJ (3*n) (3*n)) :=
  pack (Matrix.reindex (triple n) (triple n) (three (pairA x) (pairB x)))

theorem triang_free (n : ℕ) : DF (triang (n:=n)) 0 := by
  apply hardwire
  rintro ⟨i,j⟩
  obtain ⟨a,rfl⟩ := (triple n).surjective i
  obtain ⟨b,rfl⟩ := (triple n).surjective j
  simp only [triang,pack,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rcases a with a|a|a <;> rcases b with b|b|b
  · exact Or.inl ⟨(1:Sq n ℝ) a b,fun _ => rfl⟩
  · exact Or.inr ⟨.inl (a,b),fun _ => rfl⟩
  · exact Or.inl ⟨0,fun _ => rfl⟩
  · exact Or.inl ⟨0,fun _ => rfl⟩
  · exact Or.inl ⟨(1:Sq n ℝ) a b,fun _ => rfl⟩
  · exact Or.inr ⟨.inr (a,b),fun _ => rfl⟩
  · exact Or.inl ⟨0,fun _ => rfl⟩
  · exact Or.inl ⟨0,fun _ => rfl⟩
  · exact Or.inl ⟨(1:Sq n ℝ) a b,fun _ => rfl⟩

theorem multiply_of_inverse (h : Gates ext (fullRank (3*n)) inversion s) :
    Gates ext univ (matrixMap (Fin n) (Fin n) (Fin n)) s := by
  have hm : MapsTo (triang (n:=n)) univ (fullRank (3*n)) := by
    intro x _
    change IsUnit (Matrix.reindex (triple n) (triple n) (three (pairA x) (pairB x))).det
    rw [Matrix.det_reindex_self]
    exact Matrix.isUnit_det_of_right_inverse (three_mul _ _)
  apply ((h.after (triang_free n) hm).view fun i : IJ n n =>
    (triple n (.inl i.1),triple n (.inr (.inr i.2)))).congr
  intro x i
  change ((Matrix.reindex (triple n) (triple n) (three (pairA x) (pairB x)))⁻¹)
    (triple n (.inl i.1)) (triple n (.inr (.inr i.2))) = _
  rw [Matrix.inv_reindex, Matrix.inv_eq_right_inv (three_mul _ _),Matrix.reindex_apply,
    Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

end MatrixComplexity.RidgePrediction
