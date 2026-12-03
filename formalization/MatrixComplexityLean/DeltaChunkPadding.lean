import MatrixComplexityLean.DeltaBlockTriangularInverse
import Mathlib.Data.Nat.Log

/-!
# Padding a Delta chunk to the recursive size

Pad the residual matrix by an identity block on the trailing coordinates. The inverse
computed at the padded size restricts to an inverse of the original residual matrix.
-/

namespace MatrixComplexity.DeltaRule

open Matrix

variable {R : Type*} [CommRing R]

/-- The least power of two large enough to contain the original block. -/
abbrev paddedChunkLength (r : ℕ) : ℕ := 2 ^ Nat.clog 2 r

theorem le_paddedChunkLength (r : ℕ) : r ≤ paddedChunkLength r :=
  Nat.le_pow_clog (by decide : 1 < 2) r

theorem paddedChunkLength_lt_twice {r : ℕ} (hr : 0 < r) : paddedChunkLength r < 2 * r := by
  unfold paddedChunkLength
  cases hc : Nat.clog 2 r with
  | zero =>
    simp only [pow_zero]
    omega
  | succ k =>
    have hclog : k < Nat.clog 2 r := by
      simpa only [hc] using Nat.lt_succ_self k
    have hk : 2 ^ k < r := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hclog
    calc
      2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      _ < r * 2 := Nat.mul_lt_mul_of_pos_right hk (by decide)
      _ = 2 * r := Nat.mul_comm r 2

/-- The original indices occupy the initial segment, followed by the padding indices. -/
def paddedChunkIndex (r : ℕ) : Fin r ⊕ Fin (paddedChunkLength r - r) ≃ Fin (paddedChunkLength r) :=
  finSumFinEquiv.trans (finCongr (by
    rw [Nat.add_comm, Nat.sub_add_cancel (le_paddedChunkLength r)]))

/-- Pad a square matrix by the identity on the trailing block and zero cross terms. -/
def padChunkMatrix {r : ℕ} (M : Matrix (Fin r) (Fin r) R) :
    Matrix (Fin (paddedChunkLength r)) (Fin (paddedChunkLength r)) R :=
  Matrix.reindexRingEquiv R (paddedChunkIndex r) (Matrix.fromBlocks M 0 0 1)

/-- Restrict a padded matrix to its leading principal block. -/
def trimChunkMatrix (r : ℕ) (M : Matrix (Fin (paddedChunkLength r)) (Fin (paddedChunkLength r)) R) :
    Matrix (Fin r) (Fin r) R :=
  ((Matrix.reindexRingEquiv R (paddedChunkIndex r)).symm M).toBlocks₁₁

theorem trimChunkMatrix_apply (r : ℕ)
    (M : Matrix (Fin (paddedChunkLength r)) (Fin (paddedChunkLength r)) R) (i j : Fin r) :
    trimChunkMatrix r M i j = M (Fin.castLE (le_paddedChunkLength r) i)
      (Fin.castLE (le_paddedChunkLength r) j) := by
  have hind (v : Fin r) : paddedChunkIndex r (Sum.inl v) = Fin.castLE (le_paddedChunkLength r) v :=
    Fin.ext rfl
  change M (paddedChunkIndex r (Sum.inl i)) (paddedChunkIndex r (Sum.inl j)) = _
  simp only [hind]

theorem trimChunkMatrix_padChunkMatrix {r : ℕ} (M : Matrix (Fin r) (Fin r) R) :
    trimChunkMatrix r (padChunkMatrix M) = M := by
  simp only [trimChunkMatrix, padChunkMatrix, RingEquiv.symm_apply_apply, Matrix.toBlocks_fromBlocks₁₁]

theorem UnitLowerTriangular.padChunkMatrix {r : ℕ} {M : Matrix (Fin r) (Fin r) R}
    (hM : UnitLowerTriangular M) : UnitLowerTriangular (padChunkMatrix M) :=
  UnitLowerTriangular.reindex_fromBlocks (paddedChunkIndex r) (fun _ => rfl) (fun _ => rfl)
    (G := 0) hM (unitLowerTriangular_one _)

theorem UnitLowerTriangular.trimChunkMatrix {r : ℕ}
    {M : Matrix (Fin (paddedChunkLength r)) (Fin (paddedChunkLength r)) R}
    (hM : UnitLowerTriangular M) : UnitLowerTriangular (trimChunkMatrix r M) := by
  refine ⟨fun i => by rw [trimChunkMatrix_apply]; exact hM.diagonal _, ?_⟩
  intro i j hij
  rw [trimChunkMatrix_apply]
  exact hM.above (show i.val < j.val from hij)

/-- Compute the inverse by padding, running the power-of-two recursion, and trimming. -/
def paddedLowerInverse {r : ℕ} (M : Matrix (Fin r) (Fin r) R) : Matrix (Fin r) (Fin r) R :=
  trimChunkMatrix r (powerTwoLowerInverse (Nat.clog 2 r) (padChunkMatrix M))

/-- The leading block of the computed inverse is a two-sided inverse of the original
matrix and is unit lower triangular. -/
theorem paddedLowerInverse_spec {r : ℕ} (M : Matrix (Fin r) (Fin r) R)
    (hM : UnitLowerTriangular M) :
    paddedLowerInverse M * M = 1 ∧ M * paddedLowerInverse M = 1 ∧
      UnitLowerTriangular (paddedLowerInverse M) := by
  let e := Matrix.reindexRingEquiv R (paddedChunkIndex r)
  let B : Matrix (Fin r ⊕ Fin (paddedChunkLength r - r))
      (Fin r ⊕ Fin (paddedChunkLength r - r)) R := Matrix.fromBlocks M 0 0 1
  let inverse := powerTwoLowerInverse (Nat.clog 2 r) (padChunkMatrix M)
  let J := e.symm inverse
  have hpad : e.symm (padChunkMatrix M) = B := e.symm_apply_apply B
  obtain ⟨hleft, hright, hunit⟩ :=
    powerTwoLowerInverse_spec (Nat.clog 2 r) (padChunkMatrix M) hM.padChunkMatrix
  have hJL : J * B = 1 := by
    simpa only [map_mul, map_one, hpad] using congrArg e.symm hleft
  have hJR : B * J = 1 := by
    simpa only [map_mul, map_one, hpad] using congrArg e.symm hright
  refine ⟨?_, ?_, hunit.trimChunkMatrix⟩
  · change J.toBlocks₁₁ * M = 1
    calc
      J.toBlocks₁₁ * M =
          (Matrix.fromBlocks J.toBlocks₁₁ J.toBlocks₁₂ J.toBlocks₂₁ J.toBlocks₂₂ * B).toBlocks₁₁ := by
        simp only [B, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁, Matrix.mul_zero, add_zero]
      _ = 1 := by
        simp only [Matrix.fromBlocks_toBlocks, hJL, ← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₁]
  · change M * J.toBlocks₁₁ = 1
    calc
      M * J.toBlocks₁₁ =
          (B * Matrix.fromBlocks J.toBlocks₁₁ J.toBlocks₁₂ J.toBlocks₂₁ J.toBlocks₂₂).toBlocks₁₁ := by
        simp only [B, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁, Matrix.zero_mul, add_zero]
      _ = 1 := by
        simp only [Matrix.fromBlocks_toBlocks, hJR, ← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₁]

/-- For a Delta chunk of any length, the leading block of the recursively computed inverse
solves the residual system of the unpadded chunk. -/
theorem Chunk.residuals_eq_paddedLowerInverse {r : ℕ} {D E : Type*} [Fintype D]
    (C : Chunk R r D E) (H : Matrix D E R) :
    C.residuals H = paddedLowerInverse C.residualMatrix *
      (Matrix.diagonal C.gate * (C.values - C.keys * H)) := by
  have hM : UnitLowerTriangular C.residualMatrix :=
    ⟨C.residualMatrix_diagonal, by
      intro i j hij
      exact C.residualMatrix_above hij⟩
  have hinv := (paddedLowerInverse_spec C.residualMatrix hM).1
  rw [← C.residualMatrix_mul_residuals H, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

end MatrixComplexity.DeltaRule
