import MatrixComplexityLean.CoefficientBorderTensorProducts
import MatrixComplexityLean.CoefficientRankIndex
import MatrixComplexityLean.RectangularRankPowerLimit
import MatrixComplexityLean.VerificationAsymptotic

/-!
# The rectangular exponent lower bound from real coefficient border rank

Powers of the matrix product tensor are matrix product tensors after
grouping coordinates by their base index tuples. The real closure
interpolation bound then applies at every power level.
-/

noncomputable section

namespace MatrixComplexity.MatrixProductVerification

open BilinearAlgorithms DeltaRule Set
open scoped BigOperators

private def tupleIndexEquiv (n d : ℕ) : Fin (n ^ d) ≃ (Fin d → Fin n) :=
  Fintype.equivOfCardEq (by simp)

private def tuplePair (m n d : ℕ) (z : Fin (m ^ d) × Fin (n ^ d)) (i : Fin d) :
    Fin m × Fin n :=
  (tupleIndexEquiv m d z.1 i, tupleIndexEquiv n d z.2 i)

private theorem matrixProductCoefficientPower_eq {m n p d : ℕ}
    (x : Fin (m ^ d) × Fin (n ^ d)) (y : Fin (n ^ d) × Fin (p ^ d))
    (z : Fin (m ^ d) × Fin (p ^ d)) :
    coefficientTensorPower (coefficientTensor
      (matrixProductPairing (K := ℝ) (m := m) (n := n) (p := p))) d
      (tuplePair m n d x, tuplePair n p d y, tuplePair m p d z) =
        rectangularCoefficients x y z := by
  let test (i : Fin d) :=
    (tuplePair m n d x i).1 = (tuplePair m p d z i).1 ∧
    (tuplePair m n d x i).2 = (tuplePair n p d y i).1 ∧
    (tuplePair n p d y i).2 = (tuplePair m p d z i).2
  have htest : x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 ↔ ∀ i, test i := by
    constructor
    · rintro ⟨h₁, h₂, h₃⟩ i
      simp [test, tuplePair, h₁, h₂, h₃]
    · intro h
      exact ⟨(tupleIndexEquiv m d).injective (funext fun i => (h i).1),
        (tupleIndexEquiv n d).injective (funext fun i => (h i).2.1),
        (tupleIndexEquiv p d).injective (funext fun i => (h i).2.2)⟩
  have hfactor (i : Fin d) :
      coefficientTensor (matrixProductPairing (K := ℝ) (m := m) (n := n) (p := p))
        (tuplePair m n d x i, tuplePair n p d y i, tuplePair m p d z i) =
          if test i then 1 else 0 := by
    simp [coefficientTensor, coefficientFlattening, matrixProductPairing_matrixUnit, test]
  simp only [coefficientTensorPower, hfactor, rectangularCoefficients, htest]
  by_cases h : ∀ i, test i
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem matrixProductCoefficientPower_decomposition {s p r d : ℕ}
    (h : CoefficientRankAtMost (coefficientTensorPower (coefficientTensor
      (matrixProductPairing (K := ℝ) (m := s) (n := p) (p := s))) d) r) :
    Nonempty (CoefficientDecomposition
      (rectangularCoefficients (I := Fin (s ^ d)) (J := Fin (p ^ d)) (K := Fin (s ^ d)))
      (Fin r)) := by
  obtain ⟨T, terms, a, b, c, hcard, he⟩ := h
  obtain ⟨A, B, C, hterms⟩ := exists_fin_rank_terms_of_card_le terms hcard a b c
  refine ⟨⟨fun t x => A t (tuplePair s p d x), fun t y => B t (tuplePair p s d y),
    fun t z => C t (tuplePair s s d z), ?_⟩⟩
  intro x y z
  rw [← matrixProductCoefficientPower_eq x y z]
  exact (he _).trans (hterms _ _ _)

private theorem rank_pos_of_matrixProductCoefficientClosure {s p r : ℕ}
    (hs : 0 < s) (hp : 0 < p)
    (hT : coefficientTensor (matrixProductPairing (K := ℝ) (m := s) (n := p) (p := s)) ∈
      closure {M | CoefficientRankAtMost M r}) : 0 < r := by
  by_contra! h
  have hr : r = 0 := by omega
  subst r
  let i : Fin s := ⟨0, hs⟩
  let j : Fin p := ⟨0, hp⟩
  let q : TensorCoordinates s p s := ((i, j), (j, i), (i, i))
  let Z : Set (TensorCoordinates s p s → ℝ) := {M | M q = 0}
  have hclosed : IsClosed Z := isClosed_eq (continuous_apply q) continuous_const
  have hsub : {M | CoefficientRankAtMost M 0} ⊆ Z := by
    rintro M ⟨T, terms, a, b, c, hcard, hm⟩
    have he : terms = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    simpa [Z, he] using hm q
  have hzero := closure_minimal hsub hclosed hT
  change coefficientTensor (matrixProductPairing (K := ℝ) (m := s) (n := p) (p := s)) q = 0 at hzero
  simp [q, coefficientTensor, coefficientFlattening, matrixProductPairing_matrixUnit] at hzero

/-- Proposition 4.2 in the exact rectangular rank exponent convention.
No complexification of the real coefficient closure is required. -/
theorem rectangularRankExponent_le_realCoefficientBorderRank
    {s p r : ℕ} (hs : 1 < s) {a : ℝ} (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ (p : ℝ))
    (hT : coefficientTensor (matrixProductPairing (K := ℝ) (m := s) (n := p) (p := s)) ∈
      closure {M | CoefficientRankAtMost M r}) :
    (s : ℝ) ^ rectangularRankExponent a ≤ (r : ℝ) := by
  have hspos : 0 < s := zero_lt_one.trans hs
  have hppos : 0 < p := Nat.cast_pos.mp ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr hspos) a).trans_le hp)
  have hr := rank_pos_of_matrixProductCoefficientClosure hspos hppos hT
  refine rectangularRankExponent_powerLowerBound hs hr ha hp
    (D := Fintype.card (TensorCoordinates s p s)) ?_
  intro k
  exact matrixProductCoefficientPower_decomposition
    (coefficientTensorPower_rankAtMost_of_mem_closure hT (k + 1))

/-- Convert the finite factor-six border-rank upper bound into the integer
gate lower bound for the rectangular product shape. -/
theorem ceil_nonlinear_lowerBound_of_realCoefficientBorder {s gates : ℕ}
    (hs : 1 < s) {a : ℝ} (ha : 0 ≤ a)
    (hT : coefficientTensor (matrixProductPairing (K := ℝ) (m := s)
      (n := ⌈(s : ℝ) ^ a⌉₊) (p := s)) ∈ closure {M | CoefficientRankAtMost M (6 * gates)}) :
    ⌈(s : ℝ) ^ rectangularRankExponent a / 6⌉₊ ≤ gates := by
  have h := rectangularRankExponent_le_realCoefficientBorderRank hs ha (Nat.le_ceil _) hT
  exact ceil_nonlinear_lowerBound_of_rank_bounds h (by simp)

end MatrixComplexity.MatrixProductVerification
