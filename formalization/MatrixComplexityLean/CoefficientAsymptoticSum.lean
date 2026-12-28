import MatrixComplexityLean.ClippingBatchedRank
import MatrixComplexityLean.CoefficientRankIndex

/-!
# The real border-rank sum inequality for equal rectangular products

A power of a batch of identical independent products is a larger batch of
identical independent products. The rank overhead in converting a real
coefficient limit to an exact power decomposition is polynomial in the power
index. The exact rank sum inequality survives this overhead.
-/

namespace MatrixComplexity.BilinearAlgorithms

open DeltaRule Filter Set
open scoped BigOperators

noncomputable section

abbrev BatchLeft (h s p : ℕ) := Fin h × (Fin s × Fin p)
abbrev BatchRight (h p t : ℕ) := Fin h × (Fin p × Fin t)
abbrev BatchOutput (h s t : ℕ) := Fin h × (Fin s × Fin t)

abbrev BatchCoefficientCoordinates (h s p t : ℕ) :=
  BatchLeft h s p × (BatchRight h p t × BatchOutput h s t)

def batchProductCoefficients (h s p t : ℕ) (e : BatchCoefficientCoordinates h s p t) : ℝ :=
  independentCopies rectangularCoefficients e.1 e.2.1 e.2.2

theorem batchProduct_rankAtMost_of_decomposition {h s p t r : ℕ}
    (D : BatchedCoefficientDecomposition h s p t r) :
    CoefficientRankAtMost (batchProductCoefficients h s p t) r :=
  ⟨Fin r, Finset.univ, D.left, D.right, D.output, by simp, fun e => D.computes e.1 e.2.1 e.2.2⟩

private def batchPowerIndex (a d : ℕ) : Fin (a ^ d) ≃ (Fin d → Fin a) :=
  Fintype.equivOfCardEq (by simp)

private def batchPowerEntries (h a b d : ℕ)
    (x : Fin (h ^ d) × (Fin (a ^ d) × Fin (b ^ d))) (i : Fin d) : Fin h × (Fin a × Fin b) :=
  (batchPowerIndex h d x.1 i, batchPowerIndex a d x.2.1 i, batchPowerIndex b d x.2.2 i)

theorem batchProductCoefficientPower_eq {h s p t d : ℕ}
    (x : BatchLeft (h ^ d) (s ^ d) (p ^ d)) (y : BatchRight (h ^ d) (p ^ d) (t ^ d))
    (z : BatchOutput (h ^ d) (s ^ d) (t ^ d)) :
    coefficientTensorPower (batchProductCoefficients h s p t) d
      (batchPowerEntries h s p d x, batchPowerEntries h p t d y, batchPowerEntries h s t d z) =
        batchProductCoefficients (h ^ d) (s ^ d) (p ^ d) (t ^ d) (x, y, z) := by
  let test (i : Fin d) : Prop :=
    (batchPowerEntries h s p d x i).1 = (batchPowerEntries h p t d y i).1 ∧
    (batchPowerEntries h s p d x i).1 = (batchPowerEntries h s t d z i).1 ∧
    (batchPowerEntries h s p d x i).2.1 = (batchPowerEntries h s t d z i).2.1 ∧
    (batchPowerEntries h s p d x i).2.2 = (batchPowerEntries h p t d y i).2.1 ∧
    (batchPowerEntries h p t d y i).2.2 = (batchPowerEntries h s t d z i).2.2
  classical
  have htest : x.1 = y.1 ∧ x.1 = z.1 ∧ x.2.1 = z.2.1 ∧ x.2.2 = y.2.1 ∧ y.2.2 = z.2.2 ↔
      ∀ i, test i := by
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩ i
      simp [test, batchPowerEntries, h₁, h₁.symm.trans h₂, h₃, h₄, h₅]
    · intro hi
      exact ⟨(batchPowerIndex h d).injective (funext fun i => (hi i).1),
        (batchPowerIndex h d).injective (funext fun i => (hi i).2.1),
        (batchPowerIndex s d).injective (funext fun i => (hi i).2.2.1),
        (batchPowerIndex p d).injective (funext fun i => (hi i).2.2.2.1),
        (batchPowerIndex t d).injective (funext fun i => (hi i).2.2.2.2)⟩
  have hfactor (i : Fin d) : batchProductCoefficients h s p t
      (batchPowerEntries h s p d x i, batchPowerEntries h p t d y i, batchPowerEntries h s t d z i) =
        if test i then 1 else 0 := by
    simp only [batchProductCoefficients, independentCopies, rectangularCoefficients, test,
      ite_and, and_assoc]
  have hbatch : batchProductCoefficients (h ^ d) (s ^ d) (p ^ d) (t ^ d) (x, y, z) =
      if ∀ i, test i then 1 else 0 := by
    simp only [← htest]
    simp only [batchProductCoefficients, independentCopies, rectangularCoefficients, ite_and, and_assoc]
  rw [hbatch]
  simp only [coefficientTensorPower, hfactor]
  by_cases hAll : ∀ i, test i
  · simp [hAll]
  · rw [if_neg hAll]
    obtain ⟨i, hi⟩ := not_forall.mp hAll
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem exactBatch_of_coefficientTensorPower_rank {h s p t d r : ℕ}
    (hRank : CoefficientRankAtMost (coefficientTensorPower (batchProductCoefficients h s p t) d) r) :
    Nonempty (BatchedCoefficientDecomposition (h ^ d) (s ^ d) (p ^ d) (t ^ d) r) := by
  obtain ⟨_, terms, a, b, c, hCard, hCoefficients⟩ := hRank
  obtain ⟨A, B, C, hTerms⟩ := exists_fin_rank_terms_of_card_le terms hCard a b c
  refine ⟨⟨fun i x => A i (batchPowerEntries _ _ _ _ x),
    fun i y => B i (batchPowerEntries _ _ _ _ y), fun i z => C i (batchPowerEntries _ _ _ _ z), ?_⟩⟩
  intro x y z
  change batchProductCoefficients (h ^ d) (s ^ d) (p ^ d) (t ^ d) (x, y, z) = _
  rw [← batchProductCoefficientPower_eq x y z]
  exact (hCoefficients _).trans (hTerms _ _ _)

private theorem base_le_of_polynomial_power_inequalities {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (D : ℕ) (h : ∀ d : ℕ, 0 < d → a ^ d ≤ ((d : ℝ) + 1) ^ D * r ^ d) : a ≤ r := by
  have hrPos : 0 < r := by
    by_contra! hz
    have hzero : r = 0 := le_antisymm hz hr
    have hbad : a ≤ 0 := by simpa [hzero] using h 1 (by decide)
    exact ha.not_ge hbad
  by_contra! hbad
  let q := a / r
  have hq : 1 < q := (one_lt_div hrPos).mpr hbad
  have hqPos := zero_lt_one.trans hq
  have hPower (d : ℕ) (hd : 0 < d) : q ^ d ≤ ((d : ℝ) + 1) ^ D := by
    rw [show q = a / r from rfl, div_pow]
    exact (div_le_iff₀ (pow_pos hrPos d)).mpr (h d hd)
  let c := 1 / (2 * q)
  have hc : 0 < c := by dsimp [c]; positivity
  have hLittle := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) D hq).bound hc
  have hSucc : Tendsto (fun n : ℕ => n + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    exact (eventually_ge_atTop k).mono fun n hn => hn.trans (Nat.le_succ n)
  have hFalse : ∀ᶠ d : ℕ in atTop, False := by
    filter_upwards [hSucc.eventually hLittle, eventually_ge_atTop (1 : ℕ)] with d hl hd
    have hSmall : ((d : ℝ) + 1) ^ D ≤ c * q ^ (d + 1) := by
      simpa only [Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (by positivity : (0:ℝ) ≤ (d:ℝ)+1) D),
        abs_of_nonneg (pow_nonneg hqPos.le (d + 1)), Nat.cast_add, Nat.cast_one] using hl
    have hHalf : c * q ^ (d + 1) = q ^ d / 2 := by
      rw [pow_succ]
      dsimp [c]
      field_simp [hqPos.ne'] <;> ring
    have hh := (hPower d hd).trans (hSmall.trans_eq hHalf)
    linarith [pow_pos hqPos d]
  obtain ⟨_, hf⟩ := hFalse.exists
  exact hf

/-- The asymptotic sum inequality for identical `(s,p,s)` products in
the real coefficient topology. -/
theorem equalRectangular_borderRank_sum {h s p r : ℕ} (hh : 0 < h) (hs : 1 < s)
    {a : ℝ} (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ p)
    (hBorder : batchProductCoefficients h s p s ∈ closure {T | CoefficientRankAtMost T r}) :
    (h : ℝ) * (s : ℝ) ^ rectangularRankExponent a ≤ r := by
  let D := Fintype.card (BatchCoefficientCoordinates h s p s)
  have hsPos : (0 : ℝ) < s := Nat.cast_pos.mpr (zero_lt_one.trans hs)
  have hBase : 0 < (h : ℝ) * (s : ℝ) ^ rectangularRankExponent a :=
    mul_pos (Nat.cast_pos.mpr hh) (Real.rpow_pos_of_pos hsPos _)
  apply base_le_of_polynomial_power_inequalities hBase (Nat.cast_nonneg r) D
  intro d hd
  have hpPower : ((↑(s ^ d) : ℝ)) ^ a ≤ (↑(p ^ d) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_pow_comm hsPos.le]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hsPos.le _) hp _
  obtain ⟨power⟩ := exactBatch_of_coefficientTensorPower_rank
    (coefficientTensorPower_rankAtMost_of_mem_closure hBorder d)
  have hExact := PerExampleGradientClipping.batched_rectangularRankExponent_lowerBound
    (pow_pos hh d) (one_lt_pow₀ hs hd.ne') ha hpPower power
  simpa only [mul_pow, Nat.cast_pow, ← Real.rpow_pow_comm hsPos.le, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, D] using hExact

theorem equalRectangular_exactRank_sum {h s p r : ℕ} (hh : 0 < h) (hs : 1 < s)
    {a : ℝ} (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ p)
    (hRank : CoefficientRankAtMost (batchProductCoefficients h s p s) r) :
    (h : ℝ) * (s : ℝ) ^ rectangularRankExponent a ≤ r :=
  equalRectangular_borderRank_sum hh hs ha hp (subset_closure hRank)

/-- At the logarithmic aspect ratio, the exponent uses the actual finite
inner size rather than a smaller power inequality. -/
theorem equalRectangular_borderRank_sum_log {h s p r : ℕ} (hh : 0 < h) (hs : 1 < s) (hp : 0 < p)
    (hBorder : batchProductCoefficients h s p s ∈ closure {T | CoefficientRankAtMost T r}) :
    (h : ℝ) * (s : ℝ) ^ rectangularRankExponent (Real.log p / Real.log s) ≤ r := by
  have hsR : (1 : ℝ) < s := Nat.one_lt_cast.mpr hs
  have hpR : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  have hLog : 0 < Real.log s := Real.log_pos hsR
  have ha : 0 ≤ Real.log p / Real.log s := div_nonneg (Real.log_nonneg hpR) hLog.le
  have heq : (s : ℝ) ^ (Real.log p / Real.log s) = p := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hsR), mul_comm, div_mul_cancel₀ _ hLog.ne',
      Real.exp_log (Nat.cast_pos.mpr hp)]
  exact equalRectangular_borderRank_sum hh hs ha heq.le hBorder

end

end MatrixComplexity.BilinearAlgorithms
