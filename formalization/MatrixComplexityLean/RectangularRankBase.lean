import MatrixComplexityLean.DeltaRankSymmetry

/-!
# Choosing the base decomposition for fast rectangular products

For each positive exponent slack, the rank exponent supplies a finite
decomposition with that slack and no multiplicative constant. The algorithm
can fix one such base before recursing on large input sizes.
-/

namespace MatrixComplexity.DeltaRule

open Filter

/-- Every positive rectangular base with equal outer dimensions has enough
rank terms to cover each pair of coordinate dimensions. -/
theorem equalOuterPairSizes_le_rank {s p r : ℕ} (hs : 0 < s) (hp : 0 < p)
    (D : CoefficientDecomposition
      (rectangularCoefficients (I := Fin s) (J := Fin p) (K := Fin s)) (Fin r)) :
    s * p ≤ r ∧ s * s ≤ r :=
  ⟨cardinal_leftInputs_le_rank hs D,
   cardinal_leftInputs_le_rank hp
    (rotateRectangularCoefficients (rotateRectangularCoefficients D))⟩

theorem eventually_exists_rectangularRankBase {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, 1 < s ∧ ∃ r : ℕ, ShapeRankAtMost a s r ∧
      (r : ℝ) ≤ (s : ℝ) ^ (rectangularRankExponent a + ε) := by
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hset : {τ | RectangularRankAdmissible a τ}.Nonempty :=
    ⟨2 + a, rectangularRankAdmissible_entrywise ha⟩
  have hInf : sInf {τ | RectangularRankAdmissible a τ} < rectangularRankExponent a + δ :=
    lt_add_of_pos_right _ hδ
  obtain ⟨τ, hτ, hb⟩ := exists_lt_of_csInf_lt hset hInf
  obtain ⟨C, hC, hgrowth⟩ := (show RectangularRankAdmissible a τ from hτ) δ hδ
  have hlarge : Tendsto (fun s : ℕ => (s : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hgrowth, tendsto_atTop.mp hlarge C, eventually_ge_atTop (2 : ℕ)]
    with s hs hconst hs₂
  obtain ⟨r, hr, hbound⟩ := hs
  have hs₁ : (1 : ℝ) ≤ s := by
    exact_mod_cast (show 1 ≤ s from (Nat.le_succ 1).trans hs₂)
  have hs₀ : 0 < (s : ℝ) := zero_lt_one.trans_le hs₁
  refine ⟨by omega, r, hr, hbound.trans ?_⟩
  calc
    C * (s : ℝ) ^ (τ + δ) ≤ (s : ℝ) ^ δ * (s : ℝ) ^ (τ + δ) :=
      mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hs₀.le _)
    _ = (s : ℝ) ^ (δ + (τ + δ)) := (Real.rpow_add hs₀ _ _).symm
    _ ≤ (s : ℝ) ^ (rectangularRankExponent a + ε) := by
      apply Real.rpow_le_rpow_of_exponent_le hs₁
      dsimp [δ] at hb ⊢
      linarith

theorem exists_rectangularRankBase {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ s r : ℕ, 1 < s ∧ ShapeRankAtMost a s r ∧
      (r : ℝ) ≤ (s : ℝ) ^ (rectangularRankExponent a + ε) := by
  obtain ⟨s, hs, r, hRank, hCost⟩ := (eventually_exists_rectangularRankBase ha hε).exists
  exact ⟨s, r, hs, hRank, hCost⟩

end MatrixComplexity.DeltaRule
