import MatrixComplexityLean.Papers

/-!
# Product verification from two padded Top-1 batches

The two batches test the two orientations of the translated orthant. Both
batches embed the operands by copying coordinates and filling the remaining
features, rows, and candidates with constants.
-/

namespace MatrixComplexity.BatchedTop1

open scoped BigOperators

abbrev PaddedFeature (n extra : ℕ) := Fin n ⊕ (Fin n ⊕ Fin extra)

def padFeature {n extra : ℕ} (x : BlockVector n) : PaddedFeature n extra → ℝ :=
  Sum.elim x.1 (Sum.elim x.2 0)

theorem padded_dot_eq_blockDot {n extra : ℕ} (x y : BlockVector n) :
    (∑ k : PaddedFeature n extra, padFeature x k * padFeature y k) = blockDot x y := by
  simp [Fintype.sum_sum_type, padFeature, blockDot, dot]

def paddedQueries {m n : ℕ} (rowPad extra : ℕ) (A Z : Fin m → Fin n → ℝ) :
    Fin (m + rowPad) → PaddedFeature n extra → ℝ :=
  Fin.addCases (fun i => padFeature (queryVector A Z i)) (fun _ => 0)

def paddedCandidates {n : ℕ} (candidatePad extra : ℕ) (B : Fin n → Fin n → ℝ) :
    Fin (n + 1 + candidatePad) → PaddedFeature n extra → ℝ :=
  Fin.addCases (fun j => padFeature (candidates B j)) (fun _ => 0)

def paddedScores {m n : ℕ} (rowPad candidatePad extra : ℕ)
    (A : Fin m → Fin n → ℝ) (B : Fin n → Fin n → ℝ) (Z : Fin m → Fin n → ℝ)
    (i : Fin (m + rowPad)) (j : Fin (n + 1 + candidatePad)) : ℝ :=
  ∑ k : PaddedFeature n extra, paddedQueries rowPad extra A Z i k *
    paddedCandidates candidatePad extra B j k

theorem paddedScores_active {m n : ℕ} (rowPad candidatePad extra : ℕ)
    (A : Fin m → Fin n → ℝ) (B : Fin n → Fin n → ℝ) (Z : Fin m → Fin n → ℝ)
    (i : Fin m) (j : Fin (n + 1)) :
    paddedScores rowPad candidatePad extra A B Z (Fin.castAdd rowPad i)
      (Fin.castAdd candidatePad j) = queryScores A B Z i j := by
  simp only [paddedScores, paddedQueries, paddedCandidates, Fin.addCases_left]
  exact padded_dot_eq_blockDot _ _

theorem paddedScores_dummy {m n : ℕ} (rowPad candidatePad extra : ℕ)
    (A : Fin m → Fin n → ℝ) (B : Fin n → Fin n → ℝ) (Z : Fin m → Fin n → ℝ)
    (i : Fin (m + rowPad)) (j : Fin candidatePad) :
    paddedScores rowPad candidatePad extra A B Z i (Fin.natAdd (n + 1) j) = 0 := by
  simp [paddedScores, paddedCandidates, Fin.addCases_right]

private theorem firstMax_paddedAnchor {n candidatePad : ℕ}
    (scores : Fin (n + 1 + candidatePad) → ℝ) :
    IsFirstMax scores (Fin.castAdd candidatePad (0 : Fin (n + 1))) ↔
      ∀ j, scores j ≤ scores (Fin.castAdd candidatePad (0 : Fin (n + 1))) := by
  refine ⟨fun h j => (h j).1, fun h j => ⟨h j, fun _ => ?_⟩⟩
  exact Nat.zero_le j.val

theorem padded_anchor_iff {m n : ℕ} (rowPad candidatePad extra : ℕ)
    (A : Fin m → Fin n → ℝ) (B : Fin n → Fin n → ℝ) (Z : Fin m → Fin n → ℝ)
    (i : Fin m) :
    IsFirstMax (paddedScores rowPad candidatePad extra A B Z (Fin.castAdd rowPad i))
        (Fin.castAdd candidatePad (0 : Fin (n + 1))) ↔
      ∀ j, matMul A B i j ≤ Z i j := by
  have hzero : paddedScores rowPad candidatePad extra A B Z (Fin.castAdd rowPad i)
      (Fin.castAdd candidatePad (0 : Fin (n + 1))) = 0 := by
    rw [paddedScores_active, anchor_score_zero]
  rw [firstMax_paddedAnchor]
  constructor
  · intro h
    apply (anchor_wins_iff_row_orthant A B Z i).mp
    rw [isFirstMax_zero_iff]
    intro j
    simpa only [paddedScores_active, hzero, anchor_score_zero] using h (Fin.castAdd candidatePad j)
  · intro h j
    rw [hzero]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [paddedScores_active, ← anchor_score_zero A B Z i]
      exact (isFirstMax_zero_iff _).mp ((anchor_wins_iff_row_orthant A B Z i).mpr h) k
    · rw [paddedScores_dummy]

private theorem matMul_neg_left {m n : ℕ}
    (A : Fin m → Fin n → ℝ) (B : Fin n → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    matMul (-A) B i j = -matMul A B i j := by
  simp [matMul, Finset.sum_neg_distrib]

/-- The construction in the extended-model square lower bound accepts
exactly when the claimed product is correct. In each batch the least-index
winner must be the anchor on the active rows. -/
theorem product_eq_iff_two_padded_anchor_tests {m n : ℕ} (rowPad candidatePad extra : ℕ)
    (A : Fin m → Fin n → ℝ) (B : Fin n → Fin n → ℝ) (Z : Fin m → Fin n → ℝ) :
    matMul A B = Z ↔
      (∀ i : Fin m, IsFirstMax (paddedScores rowPad candidatePad extra A B Z (Fin.castAdd rowPad i))
        (Fin.castAdd candidatePad (0 : Fin (n + 1)))) ∧
      (∀ i : Fin m, IsFirstMax
        (paddedScores rowPad candidatePad extra (-A) B (-Z) (Fin.castAdd rowPad i))
        (Fin.castAdd candidatePad (0 : Fin (n + 1)))) := by
  simp only [padded_anchor_iff, matMul_neg_left, Pi.neg_apply, neg_le_neg_iff]
  constructor
  · rintro rfl
    exact ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩
  · rintro ⟨h₁, h₂⟩
    exact funext fun i => funext fun j => le_antisymm (h₁ i j) (h₂ i j)

end MatrixComplexity.BatchedTop1
