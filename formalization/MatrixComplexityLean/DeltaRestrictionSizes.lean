import MatrixComplexityLean.AsymptoticGrowth

/-!
# The rounded dimensions of the Delta lower-bound restriction

The active side is a quarter of the channel count. The unused coordinates
go to the inner dimension, and the time budget is filled with complete
source/readout rounds.
-/

namespace MatrixComplexity.DeltaRule

open Filter AsymptoticCosts
open scoped Topology

def restrictionSide (m : ℕ) : ℕ := m / 4

def restrictionInner (N m : ℕ) : ℕ := N - 2 * restrictionSide m

def restrictionRounds (N m : ℕ) : ℕ := (N - restrictionSide m) / (2 * restrictionSide m)

private theorem four_mul_restrictionSide_le (m : ℕ) : 4 * restrictionSide m ≤ m := by
  simpa only [restrictionSide, Nat.mul_comm] using Nat.div_mul_le_self m 4

/-- The restriction fits the three exact input budgets, and at least half
of the state coordinates remain available for the inner dimension. -/
theorem restrictionSizes_fit {N m : ℕ} (hm : m ≤ N) :
    restrictionSide m ≤ m ∧
    2 * restrictionSide m + restrictionInner N m = N ∧
    restrictionSide m * (2 * restrictionRounds N m + 1) ≤ N ∧
    N ≤ 2 * restrictionInner N m := by
  let s := restrictionSide m
  have h4 : 4 * s ≤ N := (four_mul_restrictionSide_le m).trans hm
  have hdiv : (2 * s) * restrictionRounds N m ≤ N - s := by
    rw [restrictionRounds, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  refine ⟨Nat.div_le_self _ _, ?_, ?_, ?_⟩
  · change 2 * s + (N - 2 * s) = N
    omega
  · change s * (2 * restrictionRounds N m + 1) ≤ N
    calc
      _ = (2 * s) * restrictionRounds N m + s := by ring
      _ ≤ N - s + s := Nat.add_le_add_right hdiv s
      _ = N := Nat.sub_add_cancel (by omega)
  · change N ≤ 2 * (N - 2 * s)
    omega

/-- A positive active side yields at least one round. The discarded
remainder costs only a constant factor in the product of side and rounds. -/
theorem restrictionRounds_capacity {N m : ℕ} (hm : m ≤ N) (hs : 0 < restrictionSide m) :
    1 ≤ restrictionRounds N m ∧
      N ≤ 5 * restrictionSide m * restrictionRounds N m := by
  let s := restrictionSide m
  let h := restrictionRounds N m
  have h4 : 4 * s ≤ N := (four_mul_restrictionSide_le m).trans hm
  have htwo : 0 < 2 * s := by omega
  have hh : 1 ≤ h := (Nat.le_div_iff_mul_le htwo).mpr (by omega)
  have hrem := Nat.mod_lt (N - s) htwo
  have hdiv : (N - s) % (2 * s) + (2 * s) * h = N - s := Nat.mod_add_div (N - s) (2 * s)
  refine ⟨hh, ?_⟩
  change N ≤ (5 * s) * h
  have h3 : 3 * s ≤ (3 * s) * h := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (3 * s) hh
  calc
    N ≤ (2 * s) * h + 3 * s := by omega
    _ ≤ (2 * s) * h + (3 * s) * h := Nat.add_le_add_left h3 _
    _ = (5 * s) * h := by ring

private theorem eventually_ge_constant_of_lowerBound {cost : ℕ → ℝ} {b : ℝ}
    (hb : 0 < b) (hcost : LowerBound cost b) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, B ≤ cost N := by
  have he : 0 < b / 2 := half_pos hb
  have hexp : 0 < b - b / 2 := by linarith
  have hpower : Tendsto (fun N : ℕ => (N : ℝ) ^ (b - b / 2)) atTop atTop :=
    (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
  exact (hcost _ he).mp ((tendsto_atTop.mp hpower B).mono (fun _ hN hm => hN.trans hm))

/-- Dividing the channel count by four and rounding down preserves its
positive lower exponent. -/
theorem restrictionSide_lowerBound (m : ℕ → ℕ) {b : ℝ} (hb : 0 < b)
    (hm : LowerBound (fun N => (m N : ℝ)) b) :
    LowerBound (fun N => (restrictionSide (m N) : ℝ)) b := by
  have hscaled : ∀ᶠ N : ℕ in atTop, (m N : ℝ) ≤ 8 * (restrictionSide (m N) : ℝ) := by
    filter_upwards [eventually_ge_constant_of_lowerBound hb hm 8] with N hN
    have hN' : 8 ≤ m N := by exact_mod_cast hN
    have hi : m N ≤ 8 * (m N / 4) := by omega
    exact_mod_cast hi
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hscaled, hm δ hδ, tendsto_atTop.mp ht 8, eventually_ge_atTop (1 : ℕ)] with
    N hs hlo h8 hN
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  refine le_of_mul_le_mul_left ?_ (by norm_num : (0 : ℝ) < 8)
  calc
    8 * (N : ℝ) ^ (b - ε) ≤ (N : ℝ) ^ δ * (N : ℝ) ^ (b - ε) :=
      mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hp.le _)
    _ = (N : ℝ) ^ (b - δ) := by
      rw [← Real.rpow_add hp]
      congr 1
      dsimp [δ]
      ring
    _ ≤ 8 * (restrictionSide (m N) : ℝ) := hlo.trans hs

/-- Dividing the channel count by four preserves the admissible upper
exponent as well. -/
theorem restrictionSide_admissible (m : ℕ → ℕ) {b : ℝ}
    (hm : Admissible (fun N => (m N : ℝ)) b) :
    Admissible (fun N => (restrictionSide (m N) : ℝ)) b := by
  intro ε hε
  obtain ⟨C, hC, hcost⟩ := hm ε hε
  refine ⟨C, hC, hcost.mono (fun N hN => ?_)⟩
  exact (Nat.cast_le.mpr (Nat.div_le_self (m N) 4)).trans hN

/-- If the channel count has exponent (b>0), the exact rounded number
of complete rounds has lower exponent (1-b). -/
theorem restrictionRounds_lowerBound (m : ℕ → ℕ) {b : ℝ} (hb : 0 < b)
    (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hlower : LowerBound (fun N => (m N : ℝ)) b)
    (hupper : Admissible (fun N => (m N : ℝ)) b) :
    LowerBound (fun N => (restrictionRounds N (m N) : ℝ)) (1 - b) := by
  have hside := restrictionSide_lowerBound m hb hlower
  have hsideUpper := restrictionSide_admissible m hupper
  have hpos := eventually_ge_constant_of_lowerBound hb hside 1
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hbudget, hpos, eventually_le_rpow_of_admissible hsideUpper hδ,
    tendsto_atTop.mp ht 5, eventually_ge_atTop (1 : ℕ)] with N hN hs hsmax h5 hNpos
  let s := restrictionSide (m N)
  let h := restrictionRounds N (m N)
  have hs' : 1 ≤ s := by exact_mod_cast hs
  have hh : (N : ℝ) ≤ 5 * (s : ℝ) * (h : ℝ) := by
    exact_mod_cast (restrictionRounds_capacity hN hs').2
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hsmall : (N : ℝ) ^ (1 - b - δ) ≤ 5 * (h : ℝ) := by
    refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hp (b + δ))
    calc
      (N : ℝ) ^ (b + δ) * (N : ℝ) ^ (1 - b - δ) = (N : ℝ) := by
        rw [← Real.rpow_add hp, show b + δ + (1 - b - δ) = 1 by ring, Real.rpow_one]
      _ ≤ 5 * (s : ℝ) * (h : ℝ) := hh
      _ ≤ 5 * (N : ℝ) ^ (b + δ) * (h : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmax (by norm_num : (0 : ℝ) ≤ 5))
          (Nat.cast_nonneg h)
      _ = (N : ℝ) ^ (b + δ) * (5 * (h : ℝ)) := by ring
  refine le_of_mul_le_mul_left ?_ (by norm_num : (0 : ℝ) < 5)
  calc
    5 * (N : ℝ) ^ (1 - b - ε) ≤ (N : ℝ) ^ δ * (N : ℝ) ^ (1 - b - ε) :=
      mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hp.le _)
    _ = (N : ℝ) ^ (1 - b - δ) := by
      rw [← Real.rpow_add hp]
      congr 1
      dsimp [δ]
      ring
    _ ≤ 5 * (h : ℝ) := hsmall

/-- All active dimensions are nondegenerate at sufficiently large sizes. -/
theorem eventually_validRestrictionSizes (m : ℕ → ℕ) {b : ℝ} (hb : 0 < b)
    (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hlower : LowerBound (fun N => (m N : ℝ)) b) :
    ∀ᶠ N : ℕ in atTop, 1 < restrictionSide (m N) ∧
      1 < restrictionInner N (m N) ∧ 0 < restrictionRounds N (m N) := by
  have hside := restrictionSide_lowerBound m hb hlower
  filter_upwards [hbudget, eventually_ge_constant_of_lowerBound hb hside 2] with N hN hs
  have hs' : 2 ≤ restrictionSide (m N) := by exact_mod_cast hs
  have h4 := (four_mul_restrictionSide_le (m N)).trans hN
  have hp := (restrictionSizes_fit hN).2.2.2
  have hh := (restrictionRounds_capacity hN (by omega)).1
  exact ⟨by omega, by omega, hh⟩

/-- Any fixed inner exponent strictly below (1/b) fits the rounded active
shape. The strict inequality accommodates subpolynomial growth in the
number of original value channels. -/
theorem eventually_innerExponent_fits (m : ℕ → ℕ) {b a : ℝ} (ha : 0 ≤ a)
    (hba : b * a < 1) (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hupper : Admissible (fun N => (m N : ℝ)) b) :
    ∀ᶠ N : ℕ in atTop,
      (restrictionSide (m N) : ℝ) ^ a ≤ (restrictionInner N (m N) : ℝ) := by
  have hslack : ∃ δ : ℝ, 0 < δ ∧ (b + δ) * a < 1 := by
    rcases ha.eq_or_lt with hz | hpos
    · exact ⟨1, zero_lt_one, by simp [← hz]⟩
    · have hlt : b < 1 / a := (lt_div_iff₀ hpos).mpr hba
      obtain ⟨c, hbc, hca⟩ := exists_between hlt
      refine ⟨c - b, sub_pos.mpr hbc, ?_⟩
      rw [show b + (c - b) = c by ring]
      exact (lt_div_iff₀ hpos).mp hca
  obtain ⟨δ, hδ, hγ⟩ := hslack
  let γ := (b + δ) * a
  have hgap : 0 < 1 - γ := sub_pos.mpr hγ
  have hgrow : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - γ)) atTop atTop :=
    (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
  filter_upwards [hbudget, eventually_le_rpow_of_admissible
    (restrictionSide_admissible m hupper) hδ, tendsto_atTop.mp hgrow 2,
    eventually_ge_atTop (1 : ℕ)] with N hN hs htwo hnpos
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hnpos
  have hp : (N : ℝ) ≤ 2 * (restrictionInner N (m N) : ℝ) := by
    exact_mod_cast (restrictionSizes_fit hN).2.2.2
  have hle : (N : ℝ) ^ γ ≤ (restrictionInner N (m N) : ℝ) := by
    refine le_of_mul_le_mul_left ?_ (by norm_num : (0 : ℝ) < 2)
    calc
      2 * (N : ℝ) ^ γ ≤ (N : ℝ) ^ (1 - γ) * (N : ℝ) ^ γ :=
        mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hNpos.le _)
      _ = N := by rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
      _ ≤ 2 * (restrictionInner N (m N) : ℝ) := hp
  calc
    (restrictionSide (m N) : ℝ) ^ a ≤ ((N : ℝ) ^ (b + δ)) ^ a :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hs ha
    _ = (N : ℝ) ^ γ := (Real.rpow_mul hNpos.le _ _).symm
    _ ≤ _ := hle

/-- The finite amortized rank inequality for these rounded parameters
gives a work lower exponent. In particular, the subtracted one rank term
per round changes only the constant. -/
theorem lowerBound_of_restrictionRank (m : ℕ → ℕ) (work : ℕ → ℝ)
    {b ω : ℝ} (hb : 0 < b) (hω : 0 < ω)
    (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hlower : LowerBound (fun N => (m N : ℝ)) b)
    (hupper : Admissible (fun N => (m N : ℝ)) b)
    (hfinite : ∀ᶠ N : ℕ in atTop, (restrictionRounds N (m N) : ℝ) *
      ((restrictionSide (m N) : ℝ) ^ ω - 1) ≤ 2 * work N) :
    LowerBound work (1 - b + b * ω) := by
  let γ := 1 - b + b * ω
  let side (N : ℕ) : ℝ := restrictionSide (m N)
  let rounds (N : ℕ) : ℝ := restrictionRounds N (m N)
  have hs := restrictionSide_lowerBound m hb hlower
  have hh := restrictionRounds_lowerBound m hb hbudget hlower hupper
  have habove : ∀ᶠ N in atTop, 2 ≤ (side N) ^ ω := by
    filter_upwards [eventually_ge_constant_of_lowerBound hb hs ((2 : ℝ) ^ (1 / ω))] with N hN
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hN hω.le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hω.ne',
      Real.rpow_one] at hpow
    exact hpow
  intro ε hε
  let δ := (ε / 2) / (1 + ω)
  have hplus : 0 < 1 + ω := by linarith
  have hδ : 0 < δ := div_pos (half_pos hε) hplus
  have hδeq : δ * (1 + ω) = ε / 2 := div_mul_cancel₀ _ hplus.ne'
  have hlarge : Tendsto (fun N : ℕ => (N : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hs δ hδ, hh δ hδ, habove, hfinite,
    tendsto_atTop.mp hlarge 4, eventually_ge_atTop (1 : ℕ)] with N hsN hhN ha hf h4 hN
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrounds : 0 ≤ rounds N := Nat.cast_nonneg _
  have hscale : (1 - b - δ) + (b - δ) * ω = γ - ε / 2 := by
    dsimp only [γ]
    nlinarith [hδeq]
  have hprod : (N : ℝ) ^ (γ - ε / 2) ≤ rounds N * side N ^ ω := by
    rw [← hscale, Real.rpow_add hp, Real.rpow_mul hp.le]
    exact mul_le_mul hhN
      (Real.rpow_le_rpow (Real.rpow_nonneg hp.le _) hsN hω.le)
      (Real.rpow_nonneg (Real.rpow_nonneg hp.le _) _) hrounds
  have hwork : rounds N * side N ^ ω ≤ 4 * work N := by
    calc
      _ ≤ rounds N * (2 * (side N ^ ω - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hrounds
      _ = 2 * (rounds N * (side N ^ ω - 1)) := by ring
      _ ≤ 4 * work N := by
        have h := mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 2)
        linarith
  refine le_of_mul_le_mul_left ?_ (by norm_num : (0 : ℝ) < 4)
  calc
    4 * (N : ℝ) ^ (γ - ε) ≤ (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (γ - ε) :=
      mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hp.le _)
    _ = (N : ℝ) ^ (γ - ε / 2) := by
      rw [← Real.rpow_add hp]
      congr 1
      ring
    _ ≤ 4 * work N := hprod.trans hwork

end MatrixComplexity.DeltaRule
