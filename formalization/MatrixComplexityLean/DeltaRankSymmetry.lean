import MatrixComplexityLean.DeltaExponentMonotonicity

/-!
# Rotating the three dimensions of the rank exponent

The upper and lower constructions use different cyclic orders of the
same rectangular multiplication tensor. Rotating the coefficient
factors gives the same number of rank terms.
-/

noncomputable section

namespace MatrixComplexity.DeltaRule

open Filter
open scoped BigOperators

/-- Cycle the three factors of a rectangular product tensor. -/
def rotateRectangularCoefficients {m n p r : ℕ}
    (D : CoefficientDecomposition
      (rectangularCoefficients (I := Fin m) (J := Fin n) (K := Fin p)) (Fin r)) :
    CoefficientDecomposition
      (rectangularCoefficients (I := Fin n) (J := Fin p) (K := Fin m)) (Fin r) where
  left t x := D.right t x
  right t y := D.output t y.swap
  output t z := D.left t z.swap
  computes x y z := by
    have htest : (x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2) ↔
        (z.2 = y.2 ∧ z.1 = x.1 ∧ x.2 = y.1) := by
      constructor
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨h₃.symm, h₁.symm, h₂⟩
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨h₂.symm, h₃, h₁.symm⟩
    have hcoeff : rectangularCoefficients x y z =
        rectangularCoefficients z.swap x y.swap := by
      simp only [rectangularCoefficients, Prod.fst_swap, Prod.snd_swap, htest]
    rw [hcoeff, D.computes]
    apply Finset.sum_congr rfl
    intro t _
    ring

theorem rectangularCoefficients_nonempty_rotate_iff (m n p r : ℕ) :
    Nonempty (CoefficientDecomposition
      (rectangularCoefficients (I := Fin m) (J := Fin n) (K := Fin p)) (Fin r)) ↔
    Nonempty (CoefficientDecomposition
      (rectangularCoefficients (I := Fin n) (J := Fin p) (K := Fin m)) (Fin r)) := by
  constructor
  · rintro ⟨D⟩
    exact ⟨rotateRectangularCoefficients D⟩
  · rintro ⟨D⟩
    exact ⟨rotateRectangularCoefficients (rotateRectangularCoefficients D)⟩

/-- The paper's rank upper bound for dimensions
((N,lceil N^bceil,lceil N^bceil)). -/
def LongFirstRankBigO (b τ : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∃ r : ℕ,
    Nonempty (CoefficientDecomposition (rectangularCoefficients
      (I := Fin N) (J := Fin ⌈(N : ℝ) ^ b⌉₊) (K := Fin ⌈(N : ℝ) ^ b⌉₊)) (Fin r)) ∧
      (r : ℝ) ≤ C * (N : ℝ) ^ τ

/-- The exponent used for the active restriction is exactly the rank
exponent at the original weights ((1,b,b)). -/
theorem poweredOuterRankExponent_eq_longFirst {b : ℝ} (hb : 0 < b) :
    poweredOuterRankExponent b = sInf {τ | LongFirstRankBigO b τ} := by
  rw [poweredOuterRankExponent_eq_bigO hb]
  congr 1
  ext τ
  change PoweredOuterRankBigO b τ ↔ LongFirstRankBigO b τ
  constructor
  · rintro ⟨C, hC, hr⟩
    refine ⟨C, hC, hr.mono (fun N hN => ?_)⟩
    obtain ⟨r, hD, hsize⟩ := hN
    exact ⟨r, (rectangularCoefficients_nonempty_rotate_iff _ _ _ _).mp hD, hsize⟩
  · rintro ⟨C, hC, hr⟩
    refine ⟨C, hC, hr.mono (fun N hN => ?_)⟩
    obtain ⟨r, hD, hsize⟩ := hN
    exact ⟨r, (rectangularCoefficients_nonempty_rotate_iff _ _ _ _).mpr hD, hsize⟩

end MatrixComplexity.DeltaRule
