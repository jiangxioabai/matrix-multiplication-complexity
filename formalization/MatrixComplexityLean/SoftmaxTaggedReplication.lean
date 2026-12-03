import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tagged replication for softmax sampling

Each candidate produces equally many tokens with score offsets zero and
two. The two tags preserve the distribution on candidates while separating
the token law from the uniform law.
-/

namespace MatrixComplexity.SoftmaxSampling

noncomputable section

open scoped BigOperators

variable {I : Type*} [Fintype I]

abbrev TaggedToken (I : Type*) (r : ℕ) := I × (Fin r × Bool)

noncomputable def weightLaw (weight : I → ℝ) (i : I) : ℝ :=
  weight i / ∑ j, weight j

def taggedOffset (tag : Bool) : ℤ := if tag then 2 else 0

theorem scoreWeight_taggedOffset (score : ℤ) (tag : Bool) :
    (2 : ℝ) ^ (score + taggedOffset tag) =
      if tag then 4 * (2 : ℝ) ^ score else (2 : ℝ) ^ score := by
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  cases tag <;> norm_num [taggedOffset, mul_comm]

def taggedWeight (weights : I → ℝ) {r : ℕ} (token : TaggedToken I r) : ℝ :=
  if token.2.2 then 4 * weights token.1 else weights token.1

private theorem sum_taggedWeights_at_candidate (weights : I → ℝ) (r : ℕ) (i : I) :
    (∑ c : Fin r × Bool, taggedWeight weights (i, c)) = 5 * (r : ℝ) * weights i := by
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_const, Fintype.sum_bool, taggedWeight] <;> ring

theorem sum_taggedWeights (weights : I → ℝ) (r : ℕ) :
    (∑ tok : TaggedToken I r, taggedWeight weights tok) = 5 * (r : ℝ) * ∑ i, weights i := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => sum_taggedWeights_at_candidate weights r i)

/-- Projecting the replicated tagged tokens to their candidate recovers
exactly the original normalized law. -/
theorem sum_taggedLaw_at_candidate (weights : I → ℝ) {r : ℕ} (hr : 0 < r) (i : I) :
    (∑ c : Fin r × Bool, weightLaw (taggedWeight (r := r) weights) (i, c)) =
      weightLaw weights i := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp only [weightLaw]
  rw [← Finset.sum_div, sum_taggedWeights, sum_taggedWeights_at_candidate]
  by_cases h : ∑ j, weights j = 0
  · simp [h]
  · field_simp [hr', h] <;> ring

/-- Every tagged token has probability at most `4/(5r)`. -/
theorem taggedLaw_atom_le (weights : I → ℝ) (hweights : ∀ i, 0 ≤ weights i)
    {r : ℕ} (hr : 0 < r) (tok : TaggedToken I r) :
    weightLaw (taggedWeight weights) tok ≤ 4 / (5 * (r : ℝ)) := by
  have hr' : 0 < 5 * (r : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hr)
  have hsum : 0 ≤ ∑ j, weights j := Finset.sum_nonneg fun i _ => hweights i
  have hweight : weights tok.1 ≤ ∑ j, weights j :=
    Finset.single_le_sum (fun i _ => hweights i) (Finset.mem_univ _)
  have htag : taggedWeight weights tok ≤ 4 * (∑ j, weights j) := by
    unfold taggedWeight
    split
    · exact mul_le_mul_of_nonneg_left hweight (by norm_num)
    · linarith [hweights tok.1]
  unfold weightLaw
  rw [sum_taggedWeights]
  rcases hsum.eq_or_lt with hzero | hpos
  · rw [← hzero]
    simp only [mul_zero, div_zero]
    exact div_nonneg (by norm_num) hr'.le
  · calc
      _ ≤ (4 * ∑ j, weights j) / (5 * (r : ℝ) * ∑ j, weights j) :=
        div_le_div_of_nonneg_right htag (mul_pos hr' hpos).le
      _ = _ := by field_simp [hr'.ne', hpos.ne'] <;> ring

/-- The tag with offset two has mass four fifths under the sampled law. -/
theorem taggedLaw_mass_highTag (weights : I → ℝ) {r : ℕ}
    (hr : 0 < r) (hweight : (∑ j, weights j) ≠ 0) :
    (∑ i, ∑ c : Fin r, weightLaw (taggedWeight weights) (i, c, true)) = 4 / 5 := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp only [weightLaw, sum_taggedWeights]
  simp only [taggedWeight, ite_true]
  calc
    _ = (∑ i, (r : ℝ) * (4 * weights i)) / (5 * (r : ℝ) * ∑ j, weights j) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_div]
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      field_simp [hr', hweight] <;> ring

/-- The uniform law has mass one half on the high tag, so this event yields
the paper's total variation lower bound of three tenths. -/
theorem taggedLaw_highTag_event_difference [Nonempty I] (weights : I → ℝ) {r : ℕ}
    (hr : 0 < r) (hweight : (∑ j, weights j) ≠ 0) :
    |(∑ i, ∑ c : Fin r, weightLaw (taggedWeight weights) (i, c, true)) -
      ∑ _i : I, ∑ _c : Fin r, (Fintype.card (TaggedToken I r) : ℝ)⁻¹| = 3 / 10 := by
  rw [taggedLaw_mass_highTag weights hr hweight]
  have hI : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have huniform : (∑ _i : I, ∑ _c : Fin r, (Fintype.card (TaggedToken I r) : ℝ)⁻¹) = 1 / 2 := by
    simp [Finset.sum_const, Fintype.card_prod, nsmul_eq_mul] <;> field_simp [hI, hr'] <;> ring
  rw [huniform]
  norm_num

/-- The event of returning a candidate at least `gap` points below the
reference score has mass at most `|I| * 2^(-gap)`. The reference candidate
can be chosen to maximize the scores. -/
theorem lowScoreMass_le (score : I → ℤ) (reference : I) (gap : ℕ) :
    (∑ i ∈ Finset.univ.filter (fun i => score i ≤ score reference - (gap : ℤ)),
      weightLaw (fun j => (2 : ℝ) ^ score j) i) ≤
      (Fintype.card I : ℝ) * (2 : ℝ) ^ (-(gap : ℤ)) := by
  let w (i : I) := (2 : ℝ) ^ score i
  let E := Finset.univ.filter (fun i => score i ≤ score reference - (gap : ℤ))
  have hw (i : I) : 0 < w i := zpow_pos (by norm_num) _
  have hZ : w reference ≤ ∑ j, w j :=
    Finset.single_le_sum (fun i _ => (hw i).le) (Finset.mem_univ reference)
  have hzpos := (hw reference).trans_le hZ
  have hgap : 0 ≤ (2 : ℝ) ^ (-(gap : ℤ)) := (zpow_pos (by norm_num) _).le
  have hterm (i : I) (hi : i ∈ E) : weightLaw w i ≤ (2 : ℝ) ^ (-(gap : ℤ)) := by
    have hscore := (Finset.mem_filter.mp hi).2
    rw [weightLaw, div_le_iff₀ hzpos]
    calc
      w i ≤ (2 : ℝ) ^ (score reference - (gap : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) hscore
      _ = (2 : ℝ) ^ (-(gap : ℤ)) * w reference := by
        rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ hgap
  have hcard : (E.card : ℝ) ≤ (Fintype.card I : ℝ) := by
    exact_mod_cast Finset.card_le_univ E
  calc
    (∑ i ∈ E, weightLaw w i) ≤ ∑ _i ∈ E, (2 : ℝ) ^ (-(gap : ℤ)) :=
      Finset.sum_le_sum hterm
    _ = (E.card : ℝ) * (2 : ℝ) ^ (-(gap : ℤ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hgap

/-- The same low-score event for an approximate law has at most `τ`
additional probability when the law has total variation distance at most `τ`. -/
theorem lowScoreMass_le_of_event_distance (score : I → ℤ) (reference : I) (gap : ℕ)
    (q : I → ℝ) (τ : ℝ)
    (hTV : ∀ E : Finset I,
      |(∑ i ∈ E, q i) - ∑ i ∈ E, weightLaw (fun j => (2 : ℝ) ^ score j) i| ≤ τ) :
    (∑ i ∈ Finset.univ.filter (fun i => score i ≤ score reference - (gap : ℤ)), q i) ≤
      (Fintype.card I : ℝ) * (2 : ℝ) ^ (-(gap : ℤ)) + τ := by
  let E := Finset.univ.filter (fun i => score i ≤ score reference - (gap : ℤ))
  have hupper := (abs_le.mp (hTV E)).2
  exact (sub_le_iff_le_add.mp hupper).trans (by
    simpa only [add_comm τ] using add_le_add_right (lowScoreMass_le score reference gap) τ)

end

end MatrixComplexity.SoftmaxSampling
