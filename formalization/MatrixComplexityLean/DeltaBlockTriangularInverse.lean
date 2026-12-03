import MatrixComplexityLean.DeltaChunkInverse
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Recursive inversion of a unit lower triangular Delta chunk

At a power-of-two size, the two diagonal blocks have half the size and are unit lower
triangular. Their recursively computed inverses can be combined by the division-free
block formula. The construction uses only ring operations and reindexing.
-/

namespace MatrixComplexity.DeltaRule

open Matrix

variable {R : Type*} [CommRing R]

/-- The split into two contiguous halves, with the left half occupying the earlier indices. -/
def powerTwoHalves (k : ℕ) : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, Nat.mul_two]))

private theorem powerTwoHalves_left_val (k : ℕ) (i : Fin (2 ^ k)) :
    (powerTwoHalves k (Sum.inl i)).val = i.val := rfl

private theorem powerTwoHalves_right_val (k : ℕ) (i : Fin (2 ^ k)) :
    (powerTwoHalves k (Sum.inr i)).val = 2 ^ k + i.val := rfl

/-- View a square power-of-two matrix as four blocks of half the side length. -/
def splitPowerTwoMatrix (k : ℕ) (M : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R) :
    Matrix (Fin (2 ^ k) ⊕ Fin (2 ^ k)) (Fin (2 ^ k) ⊕ Fin (2 ^ k)) R :=
  (Matrix.reindexRingEquiv R (powerTwoHalves k)).symm M

/-- A unit lower triangular matrix has diagonal entries one and upper entries zero. -/
structure UnitLowerTriangular {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Prop where
  diagonal : ∀ i, M i i = 1
  above : ∀ ⦃i j⦄, i < j → M i j = 0

/-- The identity is unit lower triangular on an index set of any size. -/
theorem unitLowerTriangular_one (n : ℕ) :
    UnitLowerTriangular (1 : Matrix (Fin n) (Fin n) R) := by
  refine ⟨fun i => by simp, ?_⟩
  intro i j hij
  simp [hij.ne]

theorem UnitLowerTriangular.leftBlock {k : ℕ}
    {M : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R} (hM : UnitLowerTriangular M) :
    UnitLowerTriangular (splitPowerTwoMatrix k M).toBlocks₁₁ := by
  refine ⟨fun i => hM.diagonal (powerTwoHalves k (Sum.inl i)), ?_⟩
  intro i j hij
  change M (powerTwoHalves k (Sum.inl i)) (powerTwoHalves k (Sum.inl j)) = 0
  apply hM.above
  change (powerTwoHalves k (Sum.inl i)).val < (powerTwoHalves k (Sum.inl j)).val
  simpa only [powerTwoHalves_left_val] using (show i.val < j.val from hij)

theorem UnitLowerTriangular.rightBlock {k : ℕ}
    {M : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R} (hM : UnitLowerTriangular M) :
    UnitLowerTriangular (splitPowerTwoMatrix k M).toBlocks₂₂ := by
  refine ⟨fun i => hM.diagonal (powerTwoHalves k (Sum.inr i)), ?_⟩
  intro i j hij
  change M (powerTwoHalves k (Sum.inr i)) (powerTwoHalves k (Sum.inr j)) = 0
  apply hM.above
  change (powerTwoHalves k (Sum.inr i)).val < (powerTwoHalves k (Sum.inr j)).val
  simpa only [powerTwoHalves_right_val] using Nat.add_lt_add_left (show i.val < j.val from hij) (2 ^ k)

theorem UnitLowerTriangular.upperRight_eq_zero {k : ℕ}
    {M : Matrix (Fin (2 ^ (k + 1))) (Fin (2 ^ (k + 1))) R} (hM : UnitLowerTriangular M) :
    (splitPowerTwoMatrix k M).toBlocks₁₂ = 0 := by
  ext i j
  change M (powerTwoHalves k (Sum.inl i)) (powerTwoHalves k (Sum.inr j)) = 0
  apply hM.above
  change (powerTwoHalves k (Sum.inl i)).val < (powerTwoHalves k (Sum.inr j)).val
  rw [powerTwoHalves_left_val, powerTwoHalves_right_val]
  exact i.isLt.trans_le (Nat.le_add_right _ _)

private theorem join_blocks_apply {L M N : Type*} [Fintype L] [Fintype M] [Fintype N]
    (e : L ⊕ M ≃ N) (B : Matrix (L ⊕ M) (L ⊕ M) R) (i j : L ⊕ M) :
    Matrix.reindexRingEquiv R e B (e i) (e j) = B i j := by
  change B (e.symm (e i)) (e.symm (e j)) = B i j
  simp only [Equiv.symm_apply_apply]

/-- Concatenating unit lower triangular diagonal blocks, with a zero upper-right block,
preserves triangularity in the contiguous ordering. -/
theorem UnitLowerTriangular.reindex_fromBlocks {m n p : ℕ} (e : Fin m ⊕ Fin n ≃ Fin p)
    (left_val : ∀ i : Fin m, (e (Sum.inl i)).val = i.val)
    (right_val : ∀ i : Fin n, (e (Sum.inr i)).val = m + i.val)
    {A : Matrix (Fin m) (Fin m) R} {G : Matrix (Fin n) (Fin m) R}
    {C : Matrix (Fin n) (Fin n) R}
    (hA : UnitLowerTriangular A) (hC : UnitLowerTriangular C) :
    UnitLowerTriangular (Matrix.reindexRingEquiv R e (Matrix.fromBlocks A 0 G C)) := by
  refine ⟨?_, ?_⟩
  · intro i
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [join_blocks_apply]
    rcases i with i | i
    · exact hA.diagonal i
    · exact hC.diagonal i
  · intro i j hij
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [join_blocks_apply]
    rcases i with i | i <;> rcases j with j | j
    · exact hA.above (by
        change (e (Sum.inl i)).val < (e (Sum.inl j)).val at hij
        rw [Fin.lt_iff_val_lt_val]
        simpa only [left_val] using hij)
    · rfl
    · change (e (Sum.inr i)).val < (e (Sum.inl j)).val at hij
      rw [right_val, left_val] at hij
      exact (not_lt_of_ge (j.isLt.le.trans (Nat.le_add_right _ _)) hij).elim
    · exact hC.above (by
        change (e (Sum.inr i)).val < (e (Sum.inr j)).val at hij
        simp only [right_val] at hij
        exact Nat.lt_of_add_lt_add_left hij)

/-- Invert each diagonal block, then use two matrix products for the lower left block.
The base case is the identity of size one. -/
def powerTwoLowerInverse : (k : ℕ) →
    Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R
  | 0, _ => 1
  | k + 1, M =>
    let B := splitPowerTwoMatrix k M
    Matrix.reindexRingEquiv R (powerTwoHalves k)
      (lowerBlockInverse (powerTwoLowerInverse k B.toBlocks₁₁) B.toBlocks₂₁
        (powerTwoLowerInverse k B.toBlocks₂₂))

/-- The recursively constructed inverse is two-sided and still unit lower triangular. -/
theorem powerTwoLowerInverse_spec (k : ℕ) (M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) R)
    (hM : UnitLowerTriangular M) :
    powerTwoLowerInverse k M * M = 1 ∧ M * powerTwoLowerInverse k M = 1 ∧
      UnitLowerTriangular (powerTwoLowerInverse k M) := by
  induction k with
  | zero =>
    have hId : M = 1 := by
      ext i j
      have h : i = j := by
        apply Fin.ext
        have hi := i.isLt
        have hj := j.isLt
        simp only [pow_zero] at hi hj
        omega
      subst j
      simpa using hM.diagonal i
    simp [powerTwoLowerInverse, hId, unitLowerTriangular_one]
  | succ k ih =>
    let B := splitPowerTwoMatrix k M
    obtain ⟨hAL, hAR, hAT⟩ := ih B.toBlocks₁₁ hM.leftBlock
    obtain ⟨hCL, hCR, hCT⟩ := ih B.toBlocks₂₂ hM.rightBlock
    let e := Matrix.reindexRingEquiv R (powerTwoHalves k)
    let Ainv := powerTwoLowerInverse k B.toBlocks₁₁
    let Cinv := powerTwoLowerInverse k B.toBlocks₂₂
    let inverse := lowerBlockInverse Ainv B.toBlocks₂₁ Cinv
    have hB : B = Matrix.fromBlocks B.toBlocks₁₁ 0 B.toBlocks₂₁ B.toBlocks₂₂ := by
      have hzero : B.toBlocks₁₂ = 0 := hM.upperRight_eq_zero
      simpa only [hzero] using (Matrix.fromBlocks_toBlocks B).symm
    have hjoin : e B = M := e.apply_symm_apply M
    have hL : inverse * B = 1 :=
      (congrArg (fun A => inverse * A) hB).trans
        (lowerBlockInverse_mul _ _ _ _ _ hAL hCL)
    have hR : B * inverse = 1 :=
      (congrArg (fun A => A * inverse) hB).trans
        (mul_lowerBlockInverse _ _ _ _ _ hAR hCR)
    change e inverse * M = 1 ∧ M * e inverse = 1 ∧ UnitLowerTriangular (e inverse)
    refine ⟨?_, ?_, UnitLowerTriangular.reindex_fromBlocks (powerTwoHalves k)
      (powerTwoHalves_left_val k) (powerTwoHalves_right_val k)
      (G := -(Cinv * B.toBlocks₂₁ * Ainv)) hAT hCT⟩
    · simpa only [map_mul, hjoin, map_one] using congrArg e hL
    · simpa only [map_mul, hjoin, map_one] using congrArg e hR

/-- The recursive ring computation solves the actual residual equations of a power-of-two
Delta chunk. -/
theorem Chunk.residuals_eq_powerTwoLowerInverse {k : ℕ} {D E : Type*} [Fintype D]
    (C : Chunk R (2 ^ k) D E) (H : Matrix D E R) :
    C.residuals H = powerTwoLowerInverse k C.residualMatrix *
      (Matrix.diagonal C.gate * (C.values - C.keys * H)) := by
  have hM : UnitLowerTriangular C.residualMatrix :=
    ⟨C.residualMatrix_diagonal, by
      intro i j hij
      exact C.residualMatrix_above hij⟩
  have hinv := (powerTwoLowerInverse_spec k C.residualMatrix hM).1
  rw [← C.residualMatrix_mul_residuals H, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

end MatrixComplexity.DeltaRule
