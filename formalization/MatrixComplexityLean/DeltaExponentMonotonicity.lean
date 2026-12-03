import MatrixComplexityLean.DeltaExactRankExponent
import MatrixComplexityLean.DeltaInnerBlocking
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Varying the inner-size exponent

Increasing the inner exponent by (delta) increases an admissible rank
exponent by at most (delta). This handles the constant losses in the
Delta lower-bound restriction without a continuity assumption.
-/

namespace MatrixComplexity.DeltaRule

open Filter AsymptoticCosts
open scoped BigOperators

private theorem powerSize_mul_capacity (N : ℕ) (hN : 0 < N) (a δ : ℝ) :
    ⌈(N : ℝ) ^ (a + δ)⌉₊ ≤ ⌈(N : ℝ) ^ a⌉₊ * ⌈(N : ℝ) ^ δ⌉₊ := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul, Real.rpow_add (Nat.cast_pos.mpr hN)]
  exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)

private theorem powerSize_le_twice_power {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 ≤ δ) :
    (⌈(N : ℝ) ^ δ⌉₊ : ℝ) ≤ 2 * (N : ℝ) ^ δ := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := Real.one_le_rpow hN' hδ
  have hc := (Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg N) δ)).le
  linarith

/-- Block the inner dimension into at most `ceil(N^δ)` parts. -/
theorem RectangularRankAdmissible.add_inner {a τ δ : ℝ} (hδ : 0 ≤ δ)
    (h : RectangularRankAdmissible a τ) :
    RectangularRankAdmissible (a + δ) (τ + δ) := by
  intro ε hε
  obtain ⟨C, hC, hcost⟩ := h ε hε
  refine ⟨2 * C, mul_pos (by norm_num) hC, ?_⟩
  filter_upwards [hcost, eventually_ge_atTop (1 : ℕ)] with N hcostN hN
  obtain ⟨r, ⟨D⟩, hr⟩ := hcostN
  let q : ℕ := ⌈(N : ℝ) ^ δ⌉₊
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hq := powerSize_le_twice_power hN hδ
  refine ⟨r * q, ⟨enlargeInnerCoefficients (powerSize_mul_capacity N hN a δ) D⟩, ?_⟩
  calc
    ((r * q : ℕ) : ℝ) = (r : ℝ) * (q : ℝ) := Nat.cast_mul r q
    _ ≤ (C * (N : ℝ) ^ (τ + ε)) * (2 * (N : ℝ) ^ δ) :=
      mul_le_mul hr hq (Nat.cast_nonneg _) (mul_nonneg hC.le (Real.rpow_nonneg hNpos.le _))
    _ = (2 * C) * ((N : ℝ) ^ (τ + ε) * (N : ℝ) ^ δ) := by ring
    _ = (2 * C) * (N : ℝ) ^ (τ + δ + ε) := by
      rw [← Real.rpow_add hNpos, add_right_comm τ ε δ]

/-- Restricting the inner dimension preserves all admissible upper bounds. -/
theorem RectangularRankAdmissible.restrict_inner {a b τ : ℝ} (hab : a ≤ b)
    (h : RectangularRankAdmissible b τ) : RectangularRankAdmissible a τ := by
  intro ε hε
  obtain ⟨C, hC, hcost⟩ := h ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hcost, eventually_ge_atTop (1 : ℕ)] with N hNcost hN
  obtain ⟨r, ⟨D⟩, hr⟩ := hNcost
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsize : ⌈(N : ℝ) ^ a⌉₊ ≤ ⌈(N : ℝ) ^ b⌉₊ :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hN' hab)
  exact ⟨r, ⟨restrictRectangularShape le_rfl hsize le_rfl D⟩, hr⟩

/-- Entrywise multiplication gives an admissible exponent for every
nonnegative inner exponent. -/
theorem rectangularRankAdmissible_entrywise {a : ℝ} (ha : 0 ≤ a) :
    RectangularRankAdmissible a (2 + a) := by
  intro ε hε
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  let p := ⌈(N : ℝ) ^ a⌉₊
  refine ⟨N * N * p, ⟨entrywiseRectangularCoefficients N p N⟩, ?_⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hnpos : 0 < (N : ℝ) := zero_lt_one.trans_le hN'
  have hp := powerSize_le_twice_power hN ha
  calc
    ((N * N * p : ℕ) : ℝ) = (N : ℝ) ^ (2 : ℝ) * (p : ℝ) := by
      simp only [Nat.cast_mul, Real.rpow_two, pow_two]
    _ ≤ (N : ℝ) ^ (2 : ℝ) * (2 * (N : ℝ) ^ a) :=
      mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hnpos.le _)
    _ = 2 * (N : ℝ) ^ (2 + a) := by rw [mul_left_comm, ← Real.rpow_add hnpos]
    _ ≤ 2 * (N : ℝ) ^ (2 + a + ε) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN' (le_add_of_nonneg_right hε.le)) (by norm_num)

private theorem cardinal_outputs_le_rank {m n p r : ℕ} (hn : 0 < n)
    (D : CoefficientDecomposition
      (rectangularCoefficients (I := Fin m) (J := Fin n) (K := Fin p)) (Fin r)) :
    m * p ≤ r := by
  let j : Fin n := ⟨0, hn⟩
  let U : Matrix (Fin m × Fin p) (Fin r) ℝ :=
    fun a t => D.left t (a.1, j) * D.right t (j, a.2)
  let V : Matrix (Fin r) (Fin m × Fin p) ℝ := fun t z => D.output t z
  have hfactor : U * V = 1 := by
    ext a z
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ t, D.left t (a.1, j) * D.right t (j, a.2) * D.output t z) = _
    rw [← D.computes]
    simp [rectangularCoefficients, Prod.ext_iff]
  calc
    m * p = (1 : Matrix (Fin m × Fin p) (Fin m × Fin p) ℝ).rank := by
      simp [Matrix.rank_one, Fintype.card_prod]
    _ = (U * V).rank := by rw [hfactor]
    _ ≤ U.rank := Matrix.rank_mul_le_left U V
    _ ≤ r := by simpa using Matrix.rank_le_card_width U

/-- When an output column exists, the left input flattening has full rank. -/
theorem cardinal_leftInputs_le_rank {m n p r : ℕ} (hp : 0 < p)
    (D : CoefficientDecomposition
      (rectangularCoefficients (I := Fin m) (J := Fin n) (K := Fin p)) (Fin r)) :
    m * n ≤ r := by
  let k : Fin p := ⟨0, hp⟩
  let U : Matrix (Fin m × Fin n) (Fin r) ℝ := fun a t => D.left t a
  let V : Matrix (Fin r) (Fin m × Fin n) ℝ :=
    fun t a => D.right t (a.2, k) * D.output t (a.1, k)
  have hfactor : U * V = 1 := by
    ext a z
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ t, D.left t a * (D.right t (z.2, k) * D.output t (z.1, k))) = _
    simp_rw [← mul_assoc]
    rw [← D.computes a (z.2, k) (z.1, k)]
    simp [rectangularCoefficients, Prod.ext_iff]
  calc
    m * n = (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ).rank := by
      simp [Matrix.rank_one, Fintype.card_prod]
    _ = (U * V).rank := by rw [hfactor]
    _ ≤ U.rank := Matrix.rank_mul_le_left U V
    _ ≤ r := by simpa using Matrix.rank_le_card_width U

private theorem le_rectangularRankExponent_of_rank_lowerBound {a γ : ℝ} (ha : 0 ≤ a)
    (hRank : ∀ N r, 1 ≤ N → ShapeRankAtMost a N r → (N : ℝ) ^ γ ≤ (r : ℝ)) :
    γ ≤ rectangularRankExponent a := by
  have hset : {τ | RectangularRankAdmissible a τ}.Nonempty :=
    ⟨2 + a, rectangularRankAdmissible_entrywise ha⟩
  refine le_csInf hset (fun τ hτ => ?_)
  have hadm : Admissible (fun N : ℕ => (N : ℝ) ^ γ) τ := by
    intro ε hε
    obtain ⟨C, hC, hcost⟩ := hτ ε hε
    refine ⟨C, hC, ?_⟩
    filter_upwards [hcost, eventually_ge_atTop (1 : ℕ)] with N hNcost hN
    obtain ⟨r, hD, hr⟩ := hNcost
    exact (hRank N r hN hD).trans hr
  apply le_of_lowerBound_of_admissible ?_ hadm
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (sub_le_self _ hε.le)

/-- Recovering every output coordinate forces the rank exponent to be at
least two. -/
theorem two_le_rectangularRankExponent {a : ℝ} (ha : 0 ≤ a) :
    2 ≤ rectangularRankExponent a := by
  apply le_rectangularRankExponent_of_rank_lowerBound ha
  rintro N r hN ⟨D⟩
  have hnpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdim : 0 < ⌈(N : ℝ) ^ a⌉₊ := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hnpos _)
  rw [Real.rpow_two, pow_two]
  exact_mod_cast cardinal_outputs_le_rank hdim D

/-- With at least one output column, the left input flattening also gives
an exponent lower bound of (1+a). -/
theorem one_add_le_rectangularRankExponent {a : ℝ} (ha : 0 ≤ a) :
    1 + a ≤ rectangularRankExponent a := by
  apply le_rectangularRankExponent_of_rank_lowerBound ha
  rintro N r hN ⟨D⟩
  have hnpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let p := ⌈(N : ℝ) ^ a⌉₊
  calc
    (N : ℝ) ^ (1 + a) = (N : ℝ) * (N : ℝ) ^ a := by rw [Real.rpow_add hnpos, Real.rpow_one]
    _ ≤ (N : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hnpos.le
    _ ≤ (r : ℝ) := by exact_mod_cast cardinal_leftInputs_le_rank hN D

/-- At weights ((b,1,b)), any exact product exponent pays for the long
input dimension and at least one outer dimension. -/
theorem one_add_le_poweredOuterRankExponent {b : ℝ} (hb : 0 < b) :
    1 + b ≤ poweredOuterRankExponent b := by
  have ha : 0 ≤ 1 / b := (one_div_pos.mpr hb).le
  rw [poweredOuterRankExponent_eq hb ⟨_, rectangularRankAdmissible_entrywise ha⟩]
  calc
    1 + b = b * (1 + 1 / b) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hb.ne', add_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_add_le_rectangularRankExponent ha) hb.le

/-- The exact exponent increases by at most the amount added to the inner
size exponent. -/
theorem rectangularRankExponent_add_inner {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    rectangularRankExponent (a + δ) ≤ rectangularRankExponent a + δ := by
  have hset : {τ | RectangularRankAdmissible a τ}.Nonempty :=
    ⟨2 + a, rectangularRankAdmissible_entrywise ha⟩
  have hbelow : BddBelow {τ | RectangularRankAdmissible (a + δ) τ} :=
    ⟨0, fun _ ht => rectangularRankAdmissible_nonneg ht⟩
  have hleast : rectangularRankExponent (a + δ) - δ ≤ rectangularRankExponent a := by
    unfold rectangularRankExponent
    refine le_csInf hset (fun τ hτ => sub_le_iff_le_add.mpr ?_)
    exact csInf_le hbelow ((show RectangularRankAdmissible a τ from hτ).add_inner hδ)
  linarith

/-- The exact (O(N^	au)) bound in the paper's definition at weights
((b,1,b)). -/
def PoweredOuterRankBigO (b τ : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∃ r : ℕ,
    Nonempty (CoefficientDecomposition (rectangularCoefficients
      (I := Fin ⌈(N : ℝ) ^ b⌉₊) (J := Fin N) (K := Fin ⌈(N : ℝ) ^ b⌉₊)) (Fin r)) ∧
      (r : ℝ) ≤ C * (N : ℝ) ^ τ

/-- Taking the infimum over (O(N^	au)) rank bounds is equivalent to
taking the infimum over bounds with arbitrarily small positive slack. -/
theorem poweredOuterRankExponent_eq_bigO {b : ℝ} (hb : 0 < b) :
    poweredOuterRankExponent b = sInf {τ | PoweredOuterRankBigO b τ} := by
  let U := {τ | PoweredOuterRankAdmissible b τ}
  let V := {τ | PoweredOuterRankBigO b τ}
  have hUV : V ⊆ U := by
    intro τ hτ ε hε
    obtain ⟨C, hC, hbound⟩ := hτ
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbound, eventually_ge_atTop (1 : ℕ)] with N hNbound hN
    obtain ⟨r, hR, hr⟩ := hNbound
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact ⟨r, hR, hr.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (le_add_of_nonneg_right hε.le)) hC.le)⟩
  have hU : U.Nonempty := ⟨_, (rectangularRankAdmissible_entrywise
    (one_div_pos.mpr hb).le).to_poweredOuter hb⟩
  have hV : V.Nonempty := by
    obtain ⟨τ, hτ⟩ := hU
    exact ⟨τ + 1, hτ 1 zero_lt_one⟩
  have hUb : BddBelow U := by
    refine ⟨0, fun τ hτ => ?_⟩
    have h := (show PoweredOuterRankAdmissible b τ from hτ).to_rectangular hb
    simpa only [mul_div_cancel₀ _ hb.ne'] using
      mul_nonneg hb.le (rectangularRankAdmissible_nonneg h)
  have hVb : BddBelow V := hUb.mono hUV
  change sInf U = sInf V
  apply le_antisymm
  · exact le_csInf hV (fun τ hτ => csInf_le hUb (hUV hτ))
  · apply le_csInf hU
    intro τ hτ
    by_contra! hlt
    let δ := (sInf V - τ) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hlt)
    have hpow : τ + δ ∈ V := hτ δ hδ
    have hh := csInf_le hVb hpow
    dsimp [δ] at hh
    linarith

end MatrixComplexity.DeltaRule
