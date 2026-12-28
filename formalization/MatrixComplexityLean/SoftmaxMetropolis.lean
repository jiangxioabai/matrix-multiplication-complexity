import MatrixComplexityLean.SoftmaxTaggedReplication
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential

/-!
# The finite independence Metropolis sampler

An accepted proposal uses a ratio of two weights. Rejected proposals
contribute mass to the current token. A density cap gives a common portion
of each row, which controls total variation and the exact correction law.
-/

noncomputable section

namespace MatrixComplexity.SoftmaxSampling.Metropolis

open scoped BigOperators

variable {I : Type*} [Fintype I]

def IsLaw (p : I → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def RowStochastic (K : I → I → ℝ) : Prop := ∀ i, IsLaw (K i)

def propagate (q : I → ℝ) (K : I → I → ℝ) (j : I) : ℝ := ∑ i, q i * K i j

theorem propagate_isLaw (q : I → ℝ) (K : I → I → ℝ) (hq : IsLaw q) (hK : RowStochastic K) :
    IsLaw (propagate q K) := by
  constructor
  · intro j
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hq.1 i) ((hK i).1 j))
  · unfold propagate
    rw [Finset.sum_comm]
    have hrows (i : I) : ∑ j, K i j = 1 := (hK i).2
    simp_rw [← Finset.mul_sum, hrows, mul_one]
    exact hq.2

theorem stationary_of_detailedBalance (p : I → ℝ) (K : I → I → ℝ)
    (hK : RowStochastic K) (h : ∀ i j, p i * K i j = p j * K j i) : propagate p K = p := by
  funext j
  calc
    propagate p K j = ∑ i, p j * K j i := Finset.sum_congr rfl (fun i _ => h i j)
    _ = p j := by rw [← Finset.mul_sum, (hK j).2, mul_one]

section Kernel

variable [Nonempty I]

private theorem card_pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos

private theorem totalWeight_pos (weight : I → ℝ) (hw : ∀ i, 0 < weight i) :
    0 < ∑ i, weight i := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (hw i).trans_le (Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ i))

theorem weightLaw_pos (weight : I → ℝ) (hw : ∀ i, 0 < weight i) (i : I) :
    0 < weightLaw weight i := div_pos (hw i) (totalWeight_pos weight hw)

theorem weightLaw_isLaw (weight : I → ℝ) (hw : ∀ i, 0 < weight i) : IsLaw (weightLaw weight) := by
  refine ⟨fun i => (weightLaw_pos weight hw i).le, ?_⟩
  simp only [weightLaw, ← Finset.sum_div, div_self (totalWeight_pos weight hw).ne']

theorem weightLaw_ratio (weight : I → ℝ) (hw : ∀ i, 0 < weight i) (i j : I) :
    weightLaw weight j / weightLaw weight i = weight j / weight i := by
  unfold weightLaw
  field_simp [(hw i).ne', (totalWeight_pos weight hw).ne'] <;> ring

def uniformLaw (_ : I) : ℝ := 1 / (Fintype.card I : ℝ)

theorem uniformLaw_isLaw : IsLaw (uniformLaw : I → ℝ) := by
  have hV : 0 < (Fintype.card I : ℝ) := card_pos
  refine ⟨fun _ => div_nonneg zero_le_one hV.le, ?_⟩
  simp only [uniformLaw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hV.ne']

/-- A uniform proposal of `j`, accepted using only the ratio of weights. -/
def accepted (weight : I → ℝ) (i j : I) : ℝ := min 1 (weight j / weight i) / Fintype.card I

private theorem accepted_nonneg (weight : I → ℝ) (hw : ∀ i, 0 < weight i) (i j : I) :
    0 ≤ accepted weight i j :=
  div_nonneg (le_min zero_le_one (div_nonneg (hw j).le (hw i).le)) card_pos.le

private theorem accepted_sum_le_one (weight : I → ℝ) (i : I) : ∑ j, accepted weight i j ≤ 1 := by
  have h := uniformLaw_isLaw (I := I)
  rw [← h.2]
  exact Finset.sum_le_sum (fun j _ => div_le_div_of_nonneg_right (min_le_left _ _) card_pos.le)

variable [DecidableEq I]

/-- The diagonal also receives the rejection mass from the entire row. -/
def transition (weight : I → ℝ) (i j : I) : ℝ :=
  accepted weight i j + if j = i then 1 - ∑ l, accepted weight i l else 0

theorem transition_offDiag (weight : I → ℝ) {i j : I} (h : i ≠ j) :
    transition weight i j = min 1 (weight j / weight i) / Fintype.card I := by
  simp [transition, accepted, Ne.symm h]

theorem transition_ge_accepted (weight : I → ℝ) (i j : I) : accepted weight i j ≤ transition weight i j := by
  unfold transition
  apply le_add_of_nonneg_right
  split
  · exact sub_nonneg.mpr (accepted_sum_le_one weight i)
  · exact le_rfl

theorem transition_rowStochastic (weight : I → ℝ) (hw : ∀ i, 0 < weight i) :
    RowStochastic (transition weight) := by
  intro i
  refine ⟨fun j => (accepted_nonneg weight hw i j).trans (transition_ge_accepted weight i j), ?_⟩
  have hd : (∑ j : I, if j = i then 1 - ∑ l, accepted weight i l else 0) =
      1 - ∑ l, accepted weight i l := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  simp only [transition, Finset.sum_add_distrib, hd]
  ring

theorem scoreRatio (score : I → ℤ) (i j : I) :
    (2 : ℝ) ^ score j / (2 : ℝ) ^ score i = (2 : ℝ) ^ (score j - score i) :=
  (zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0) _ _).symm

theorem transition_score_offDiag (score : I → ℤ) {i j : I} (h : i ≠ j) :
    transition (fun l => (2 : ℝ) ^ score l) i j = min 1 ((2 : ℝ) ^ (score j - score i)) / Fintype.card I := by
  rw [transition_offDiag _ h, scoreRatio]

private theorem weighted_accepted (weight : I → ℝ) (hw : ∀ i, 0 < weight i) (i j : I) :
    weightLaw weight i * accepted weight i j = min (weightLaw weight i) (weightLaw weight j) / Fintype.card I := by
  unfold accepted
  rw [← mul_div_assoc, mul_min_of_nonneg _ _ (weightLaw_pos weight hw i).le, mul_one]
  have h : weightLaw weight i * (weight j / weight i) = weightLaw weight j := by
    unfold weightLaw
    field_simp [(hw i).ne', (totalWeight_pos weight hw).ne'] <;> ring
  rw [h]

theorem transition_detailedBalance (weight : I → ℝ) (hw : ∀ i, 0 < weight i) (i j : I) :
    weightLaw weight i * transition weight i j = weightLaw weight j * transition weight j i := by
  by_cases h : i = j
  · subst j
    rfl
  · rw [transition_offDiag _ h, transition_offDiag _ (Ne.symm h)]
    change weightLaw weight i * accepted weight i j = weightLaw weight j * accepted weight j i
    rw [weighted_accepted weight hw, weighted_accepted weight hw, min_comm]

theorem transition_stationary (weight : I → ℝ) (hw : ∀ i, 0 < weight i) :
    propagate (weightLaw weight) (transition weight) = weightLaw weight :=
  stationary_of_detailedBalance _ _ (transition_rowStochastic weight hw) (transition_detailedBalance weight hw)

theorem densityCap_one_le (weight : I → ℝ) (hw : ∀ i, 0 < weight i) {B : ℝ}
    (hcap : ∀ i, (Fintype.card I : ℝ) * weightLaw weight i ≤ B) : 1 ≤ B := by
  have hV : 0 < (Fintype.card I : ℝ) := card_pos
  apply (mul_le_mul_iff_of_pos_left hV).mp
  calc
    (Fintype.card I : ℝ) * 1 = ∑ i, (Fintype.card I : ℝ) * weightLaw weight i := by
      rw [← Finset.mul_sum, (weightLaw_isLaw weight hw).2]
    _ ≤ ∑ _i : I, B := Finset.sum_le_sum (fun i _ => hcap i)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- The supplied density cap is used only to analyze the kernel. -/
theorem transition_minorization (weight : I → ℝ) (hw : ∀ i, 0 < weight i) {B : ℝ}
    (hcap : ∀ i, (Fintype.card I : ℝ) * weightLaw weight i ≤ B) (i j : I) :
    weightLaw weight j / B ≤ transition weight i j := by
  have hB : 0 < B := zero_lt_one.trans_le (densityCap_one_le weight hw hcap)
  have hV : 0 < (Fintype.card I : ℝ) := card_pos
  have h1 : (Fintype.card I : ℝ) * weightLaw weight j / B ≤ 1 := (div_le_one hB).mpr (hcap j)
  have h2 : (Fintype.card I : ℝ) * weightLaw weight j / B ≤ weightLaw weight j / weightLaw weight i := by
    apply (div_le_div_iff₀ hB (weightLaw_pos weight hw i)).mpr
    calc
      _ = ((Fintype.card I : ℝ) * weightLaw weight i) * weightLaw weight j := by ring
      _ ≤ B * weightLaw weight j := mul_le_mul_of_nonneg_right (hcap i) (weightLaw_pos weight hw j).le
      _ = _ := mul_comm _ _
  apply le_trans _ (transition_ge_accepted weight i j)
  unfold accepted
  rw [← weightLaw_ratio weight hw i j]
  apply (le_div_iff₀ hV).mpr
  calc
    _ = (Fintype.card I : ℝ) * weightLaw weight j / B := by ring
    _ ≤ _ := le_min h1 h2

end Kernel

/-- Half the finite ℓ¹ distance, with its characterization by events below. -/
def tvDistance (q p : I → ℝ) : ℝ := (∑ i, |q i - p i|) / 2

theorem tvDistance_nonneg (q p : I → ℝ) : 0 ≤ tvDistance q p :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)

theorem tvDistance_symm (q p : I → ℝ) : tvDistance q p = tvDistance p q := by
  unfold tvDistance
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact abs_sub_comm _ _

private theorem sum_difference (q p : I → ℝ) (hq : IsLaw q) (hp : IsLaw p) :
    ∑ i, (q i - p i) = 0 := by rw [Finset.sum_sub_distrib, hq.2, hp.2, sub_self]

private theorem tvDistance_eq_positiveParts (q p : I → ℝ) (hq : IsLaw q) (hp : IsLaw p) :
    tvDistance q p = ∑ i, max (q i - p i) 0 := by
  have ha (i : I) : |q i - p i| = 2 * max (q i - p i) 0 - (q i - p i) := by
    by_cases h : 0 ≤ q i - p i
    · rw [abs_of_nonneg h, max_eq_left h]
      ring
    · rw [abs_of_neg (lt_of_not_ge h), max_eq_right (le_of_lt (lt_of_not_ge h))]
      ring
  have hsum : (∑ i, |q i - p i|) = 2 * ∑ i, max (q i - p i) 0 := by
    calc
      _ = ∑ i, (2 * max (q i - p i) 0 - (q i - p i)) :=
        Finset.sum_congr rfl (fun i _ => ha i)
      _ = _ := by
        rw [Finset.sum_sub_distrib, sum_difference q p hq hp, sub_zero, Finset.mul_sum]
  rw [tvDistance, hsum]
  ring

private theorem event_signed_le_tv (q p : I → ℝ) (hq : IsLaw q) (hp : IsLaw p) (E : Finset I) :
    ∑ i ∈ E, (q i - p i) ≤ tvDistance q p := by
  rw [tvDistance_eq_positiveParts q p hq hp]
  calc
    _ ≤ ∑ i ∈ E, max (q i - p i) 0 := Finset.sum_le_sum (fun _ _ => le_max_left _ _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) (fun _ _ _ => le_max_right _ _)

theorem event_distance_le_tv (q p : I → ℝ) (hq : IsLaw q) (hp : IsLaw p) (E : Finset I) :
    |(∑ i ∈ E, q i) - ∑ i ∈ E, p i| ≤ tvDistance q p := by
  rw [← Finset.sum_sub_distrib]
  apply abs_le.mpr
  refine ⟨?_, event_signed_le_tv q p hq hp E⟩
  have h := event_signed_le_tv p q hp hq E
  rw [tvDistance_symm p q, Finset.sum_sub_distrib] at h
  rw [Finset.sum_sub_distrib]
  linarith

/-- The event of nonnegative deviation attains the total variation bound. -/
theorem exists_event_distance_eq_tv (q p : I → ℝ) (hq : IsLaw q) (hp : IsLaw p) :
    ∃ E : Finset I, |(∑ i ∈ E, q i) - ∑ i ∈ E, p i| = tvDistance q p := by
  classical
  let E := Finset.univ.filter fun i => 0 ≤ q i - p i
  have hE : ∑ i ∈ E, (q i - p i) = ∑ i, max (q i - p i) 0 := by
    change (∑ i ∈ Finset.univ.filter (fun i => 0 ≤ q i - p i), (q i - p i)) = _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ q i - p i
    · simp [hi, max_eq_left hi]
    · simp [hi, max_eq_right (le_of_lt (lt_of_not_ge hi))]
  refine ⟨E, ?_⟩
  rw [← Finset.sum_sub_distrib, hE, ← tvDistance_eq_positiveParts q p hq hp,
    abs_of_nonneg (tvDistance_nonneg q p)]

theorem atom_distance_le_tv (q p : I → ℝ) (hq : IsLaw q) (hp : IsLaw p) (i : I) :
    |q i - p i| ≤ tvDistance q p := by
  classical
  simpa using event_distance_le_tv q p hq hp {i}

theorem tvDistance_le_one (q p : I → ℝ) (hq : IsLaw q) (hp : IsLaw p) : tvDistance q p ≤ 1 := by
  unfold tvDistance
  calc
    _ ≤ (∑ i, (q i + p i)) / 2 := div_le_div_of_nonneg_right
      (Finset.sum_le_sum (fun i _ => by
        apply abs_le.mpr
        constructor <;> linarith [hq.1 i, hp.1 i])) (by norm_num)
    _ = _ := by rw [Finset.sum_add_distrib, hq.2, hp.2]; norm_num

/-- Subtract the common mass before applying the triangle inequality. The
proof also covers the case where the common mass is the entire row. -/
theorem tvDistance_contract_of_minorization (K : I → I → ℝ) (p q v : I → ℝ) (a : ℝ)
    (hK : RowStochastic K) (hp : IsLaw p) (hq : IsLaw q) (hv : IsLaw v)
    (hmin : ∀ i j, a * p j ≤ K i j) :
    tvDistance (propagate q K) (propagate v K) ≤ (1 - a) * tvDistance q v := by
  let R (i j : I) := K i j - a * p j
  have hR (i j : I) : 0 ≤ R i j := sub_nonneg.mpr (hmin i j)
  have hAbsR (i j : I) : |R i j| = R i j := abs_of_nonneg (hR i j)
  have hRsum (i : I) : ∑ j, R i j = 1 - a := by
    simp only [R, Finset.sum_sub_distrib, ← Finset.mul_sum, (hK i).2, hp.2, mul_one]
  have hd (j : I) : propagate q K j - propagate v K j = ∑ i, (q i - v i) * R i j := by
    have hzero : ∑ i, (q i - v i) * (a * p j) = 0 := by
      rw [← Finset.sum_mul, sum_difference q v hq hv, zero_mul]
    calc
      _ = ∑ i, (q i - v i) * K i j := by simp [propagate, sub_mul, Finset.sum_sub_distrib]
      _ = _ := by simp only [R, mul_sub, Finset.sum_sub_distrib, hzero, sub_zero]
  have hL1 : (∑ j, |propagate q K j - propagate v K j|) ≤ (1 - a) * ∑ i, |q i - v i| := by
    calc
      _ = ∑ j, |∑ i, (q i - v i) * R i j| := by simp only [hd]
      _ ≤ ∑ j, ∑ i, |(q i - v i) * R i j| :=
        Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [abs_mul, hAbsR, ← Finset.mul_sum, hRsum]
        rw [← Finset.sum_mul]
        exact mul_comm _ _
  unfold tvDistance
  calc
    _ ≤ ((1 - a) * ∑ i, |q i - v i|) / 2 := div_le_div_of_nonneg_right hL1 (by norm_num)
    _ = _ := by ring

def iterate (K : I → I → ℝ) (q₀ : I → ℝ) : ℕ → I → ℝ
  | 0 => q₀
  | t + 1 => propagate (iterate K q₀ t) K

theorem iterate_isLaw (K : I → I → ℝ) (q₀ : I → ℝ) (hK : RowStochastic K) (hq : IsLaw q₀) (t : ℕ) :
    IsLaw (iterate K q₀ t) := by
  induction t with
  | zero => exact hq
  | succ t ih => exact propagate_isLaw _ _ ih hK

section Mixing

variable [Nonempty I] [DecidableEq I]

theorem transition_contract (weight : I → ℝ) (hw : ∀ i, 0 < weight i) {B : ℝ}
    (hcap : ∀ i, (Fintype.card I : ℝ) * weightLaw weight i ≤ B) (q : I → ℝ) (hq : IsLaw q) :
    tvDistance (propagate q (transition weight)) (weightLaw weight) ≤
      (1 - 1 / B) * tvDistance q (weightLaw weight) := by
  have h := tvDistance_contract_of_minorization (transition weight) (weightLaw weight) q (weightLaw weight)
    (1 / B) (transition_rowStochastic weight hw) (weightLaw_isLaw weight hw) hq (weightLaw_isLaw weight hw)
    (fun i j => by simpa [div_eq_mul_inv, mul_comm] using transition_minorization weight hw hcap i j)
  rw [transition_stationary weight hw] at h
  exact h

theorem transition_iterate_contract (weight : I → ℝ) (hw : ∀ i, 0 < weight i) {B : ℝ}
    (hcap : ∀ i, (Fintype.card I : ℝ) * weightLaw weight i ≤ B) (q : I → ℝ) (hq : IsLaw q) (t : ℕ) :
    tvDistance (iterate (transition weight) q t) (weightLaw weight) ≤
      (1 - 1 / B) ^ t * tvDistance q (weightLaw weight) := by
  have hB := densityCap_one_le weight hw hcap
  have hRate : 0 ≤ 1 - 1 / B := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hB)).mpr hB)
  induction t with
  | zero => simp [iterate]
  | succ t ih =>
    have hLaw := iterate_isLaw (transition weight) q (transition_rowStochastic weight hw) hq t
    calc
      _ ≤ (1 - 1 / B) * tvDistance (iterate (transition weight) q t) (weightLaw weight) :=
        transition_contract weight hw hcap _ hLaw
      _ ≤ (1 - 1 / B) * ((1 - 1 / B) ^ t * tvDistance q (weightLaw weight)) :=
        mul_le_mul_of_nonneg_left ih hRate
      _ = _ := by rw [pow_succ]; ring

theorem transition_iterate_tv_le (weight : I → ℝ) (hw : ∀ i, 0 < weight i) {B : ℝ}
    (hcap : ∀ i, (Fintype.card I : ℝ) * weightLaw weight i ≤ B) (q : I → ℝ) (hq : IsLaw q) (t : ℕ) :
    tvDistance (iterate (transition weight) q t) (weightLaw weight) ≤ (1 - 1 / B) ^ t := by
  have hB := densityCap_one_le weight hw hcap
  have hRate : 0 ≤ 1 - 1 / B := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hB)).mpr hB)
  exact (transition_iterate_contract weight hw hcap q hq t).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (tvDistance_le_one q (weightLaw weight) hq (weightLaw_isLaw weight hw)) (pow_nonneg hRate t))

end Mixing

def correctionLaw (η : ℝ) (q p : I → ℝ) (i : I) : ℝ := (p i - (1 - η) * q i) / η

theorem correctionLaw_isLaw_iff {η : ℝ} (hη : 0 < η) (q p : I → ℝ) (hq : IsLaw q) (hp : IsLaw p) :
    IsLaw (correctionLaw η q p) ↔ ∀ i, (1 - η) * q i ≤ p i := by
  have hsum : ∑ i, correctionLaw η q p i = 1 := by
    unfold correctionLaw
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2, hq.2, mul_one]
    field_simp [hη.ne'] <;> ring
  constructor
  · intro h i
    have hi := mul_nonneg (h.1 i) hη.le
    change 0 ≤ ((p i - (1 - η) * q i) / η) * η at hi
    rw [div_mul_cancel₀ _ hη.ne'] at hi
    exact sub_nonneg.mp hi
  · intro h
    exact ⟨fun i => div_nonneg (sub_nonneg.mpr (h i)) hη.le, hsum⟩

theorem correctionLaw_exact {η : ℝ} (hη : η ≠ 0) (q p : I → ℝ) :
    (fun i => (1 - η) * q i + η * correctionLaw η q p i) = p := by
  funext i
  unfold correctionLaw
  field_simp [hη] <;> ring

theorem exact_mixture_of_pointwise {η : ℝ} (hη : 0 < η) (q p : I → ℝ)
    (hq : IsLaw q) (hp : IsLaw p) (h : ∀ i, (1 - η) * q i ≤ p i) :
    ∃ ν : I → ℝ, IsLaw ν ∧ (fun i => (1 - η) * q i + η * ν i) = p :=
  ⟨correctionLaw η q p, (correctionLaw_isLaw_iff hη q p hq hp).mpr h, correctionLaw_exact hη.ne' q p⟩

section RowMixture

variable [Nonempty I] [DecidableEq I]

theorem transition_eq_of_cap_one (weight : I → ℝ) (hw : ∀ i, 0 < weight i)
    (hcap : ∀ i, (Fintype.card I : ℝ) * weightLaw weight i ≤ 1) (i j : I) :
    transition weight i j = weightLaw weight j := by
  have h (j' : I) : 0 ≤ transition weight i j' - weightLaw weight j' :=
    sub_nonneg.mpr (by simpa using transition_minorization weight hw hcap i j')
  have hsum := sum_difference (transition weight i) (weightLaw weight)
    (transition_rowStochastic weight hw i) (weightLaw_isLaw weight hw)
  have hj := (Finset.single_le_sum (fun t _ => h t) (Finset.mem_univ j)).trans_eq hsum
  exact sub_eq_zero.mp (le_antisymm hj (h j))

theorem transition_row_mixture (weight : I → ℝ) (hw : ∀ i, 0 < weight i) {B : ℝ} (hB : 1 < B)
    (hcap : ∀ i, (Fintype.card I : ℝ) * weightLaw weight i ≤ B) :
    ∃ R : I → I → ℝ, RowStochastic R ∧
      ∀ i j, transition weight i j = (1 / B) * weightLaw weight j + (1 - 1 / B) * R i j := by
  have hη : 0 < 1 - 1 / B := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hB)).mpr hB)
  have he : 1 - (1 - 1 / B) = 1 / B := by ring
  refine ⟨fun i => correctionLaw (1 - 1 / B) (weightLaw weight) (transition weight i), ?_, ?_⟩
  · intro i
    apply (correctionLaw_isLaw_iff hη _ _ (weightLaw_isLaw weight hw) (transition_rowStochastic weight hw i)).mpr
    intro j
    rw [he]
    simpa [div_eq_mul_inv, mul_comm] using transition_minorization weight hw hcap i j
  · intro i j
    have h := congrFun (correctionLaw_exact hη.ne' (weightLaw weight) (transition weight i)) j
    -- The left coefficient is simplified after evaluating the function equality.
    change (1 - (1 - 1 / B)) * weightLaw weight j + _ = transition weight i j at h
    rw [he] at h
    exact h.symm

end RowMixture

theorem pointwiseDomination_of_relTV {η : ℝ} (hη : η ≤ 1) (q p : I → ℝ)
    (hq : IsLaw q) (hp : IsLaw p) (hTV : ∀ i, tvDistance q p ≤ η * p i) :
    ∀ i, (1 - η) * q i ≤ p i := by
  intro i
  have habs := (atom_distance_le_tv q p hq hp i).trans (hTV i)
  have hi : q i ≤ (1 + η) * p i := by
    have hdev := (le_abs_self (q i - p i)).trans habs
    linarith
  calc
    _ ≤ (1 - η) * ((1 + η) * p i) := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hη)
    _ = ((1 - η) * (1 + η)) * p i := (mul_assoc _ _ _).symm
    _ ≤ 1 * p i := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg η]) (hp.1 i)
    _ = _ := one_mul _

section RunLength

variable [Nonempty I] [DecidableEq I]

theorem transition_iterate_tv_le_exp (weight : I → ℝ) (hw : ∀ i, 0 < weight i) {B : ℝ}
    (hcap : ∀ i, (Fintype.card I : ℝ) * weightLaw weight i ≤ B) (q : I → ℝ) (hq : IsLaw q) (t : ℕ) :
    tvDistance (iterate (transition weight) q t) (weightLaw weight) ≤ Real.exp (-(t : ℝ) / B) := by
  have hB := densityCap_one_le weight hw hcap
  have hRate : 0 ≤ 1 - 1 / B := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hB)).mpr hB)
  have hx : 1 - 1 / B ≤ Real.exp (-(1 / B)) := by
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / B))
  calc
    _ ≤ (1 - 1 / B) ^ t := transition_iterate_tv_le weight hw hcap q hq t
    _ ≤ Real.exp (-(1 / B)) ^ t := pow_le_pow_left₀ hRate hx t
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

theorem transition_integer_cap_steps (weight : I → ℝ) (hw : ∀ i, 0 < weight i) {B : ℕ}
    (hcap : ∀ i, (Fintype.card I : ℝ) * weightLaw weight i ≤ B) (q : I → ℝ) (hq : IsLaw q) (t : ℕ) :
    tvDistance (iterate (transition weight) q (B * t)) (weightLaw weight) ≤ Real.exp (-(t : ℝ)) := by
  have hB : (B : ℝ) ≠ 0 := (zero_lt_one.trans_le (densityCap_one_le weight hw hcap)).ne'
  apply (transition_iterate_tv_le_exp weight hw hcap q hq (B * t)).trans_eq
  congr 1
  rw [Nat.cast_mul]
  field_simp [hB] <;> ring

theorem transition_approximation (weight : I → ℝ) (hw : ∀ i, 0 < weight i) {B : ℕ}
    (hcap : ∀ i, (Fintype.card I : ℝ) * weightLaw weight i ≤ B) {τ : ℝ} (hτ : 0 < τ)
    (steps : ℕ) (hsteps : -Real.log τ ≤ steps) :
    tvDistance (iterate (transition weight) uniformLaw (B * steps)) (weightLaw weight) ≤ τ := by
  apply (transition_integer_cap_steps weight hw hcap uniformLaw uniformLaw_isLaw steps).trans
  rw [← Real.exp_log hτ]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem exp_neg_nat_le_dyadic (t : ℕ) : Real.exp (-(t : ℝ)) ≤ (2 : ℝ) ^ (-(t : ℤ)) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ = 1 / (Real.exp 1) ^ t := by rw [Real.exp_neg, one_div, ← Real.exp_nat_mul, mul_one]
    _ ≤ 1 / (2 : ℝ) ^ t :=
      one_div_le_one_div_of_le (pow_pos (by norm_num) _) (pow_le_pow_left₀ (by norm_num) htwo _)
    _ = _ := by rw [zpow_neg, zpow_natCast, one_div]

theorem scoreLaw_atom_lower (score : I → ℤ) (d L : ℕ)
    (hscore : ∀ i, -(d : ℤ) ≤ score i ∧ score i ≤ (d : ℤ))
    (hcard : Fintype.card I ≤ 2 ^ L) (i : I) :
    (2 : ℝ) ^ (-(2 * (d : ℤ) + (L : ℤ))) ≤ weightLaw (fun j => (2 : ℝ) ^ score j) i := by
  let w (j : I) := (2 : ℝ) ^ score j
  have hw (j : I) : 0 < w j := zpow_pos (by norm_num) _
  have hV : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hcard
  have hZ : (∑ j, w j) ≤ (2 : ℝ) ^ ((d : ℤ) + (L : ℤ)) := by
    calc
      _ ≤ ∑ _j : I, (2 : ℝ) ^ (d : ℤ) := Finset.sum_le_sum (fun j _ =>
        zpow_le_zpow_right₀ (by norm_num) (hscore j).2)
      _ = (Fintype.card I : ℝ) * (2 : ℝ) ^ (d : ℤ) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (d : ℤ) := mul_le_mul_of_nonneg_right hV (zpow_nonneg (by norm_num) _)
      _ = _ := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        simp only [zpow_natCast]
        exact mul_comm _ _
  change (2 : ℝ) ^ (-(2 * (d : ℤ) + (L : ℤ))) ≤ w i / ∑ j, w j
  apply (le_div_iff₀ (totalWeight_pos w hw)).mpr
  calc
    _ ≤ (2 : ℝ) ^ (-(2 * (d : ℤ) + (L : ℤ))) * (2 : ℝ) ^ ((d : ℤ) + (L : ℤ)) :=
      mul_le_mul_of_nonneg_left hZ (zpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (-(d : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      ring
    _ ≤ w i := zpow_le_zpow_right₀ (by norm_num) (hscore i).1

/-- The paper's run length and correction mass imply pointwise domination. -/
theorem dyadic_run_pointwise (score : I → ℤ) (d L B : ℕ)
    (hscore : ∀ i, -(d : ℤ) ≤ score i ∧ score i ≤ (d : ℤ))
    (hcard : Fintype.card I ≤ 2 ^ L)
    (hcap : ∀ i, (Fintype.card I : ℝ) * weightLaw (fun j => (2 : ℝ) ^ score j) i ≤ B) :
    let w := fun j => (2 : ℝ) ^ score j
    let q := iterate (transition w) uniformLaw (B * (2 * d + 9 * L))
    let η := (2 : ℝ) ^ (-(8 * (L : ℤ)))
    ∀ i, (1 - η) * q i ≤ weightLaw w i := by
  let w := fun j => (2 : ℝ) ^ score j
  let q := iterate (transition w) uniformLaw (B * (2 * d + 9 * L))
  let η := (2 : ℝ) ^ (-(8 * (L : ℤ)))
  have hw (i : I) : 0 < w i := zpow_pos (by norm_num) _
  have hq : IsLaw q := iterate_isLaw _ _ (transition_rowStochastic w hw) uniformLaw_isLaw _
  have hη : η ≤ 1 := by
    simpa only [η, zpow_zero] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by omega : -(8 * (L : ℤ)) ≤ 0)
  have hTV := (transition_integer_cap_steps w hw hcap uniformLaw uniformLaw_isLaw (2 * d + 9 * L)).trans
    (exp_neg_nat_le_dyadic (2 * d + 9 * L))
  apply pointwiseDomination_of_relTV hη q (weightLaw w) hq (weightLaw_isLaw w hw)
  intro i
  calc
    _ ≤ (2 : ℝ) ^ (-((2 * d + 9 * L : ℕ) : ℤ)) := hTV
    _ = η * (2 : ℝ) ^ (-(2 * (d : ℤ) + (L : ℤ))) := by
      dsimp only [η]
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (scoreLaw_atom_lower score d L hscore hcard i)
      (zpow_nonneg (by norm_num) _)

theorem dyadic_run_exact_mixture (score : I → ℤ) (d L B : ℕ)
    (hscore : ∀ i, -(d : ℤ) ≤ score i ∧ score i ≤ (d : ℤ))
    (hcard : Fintype.card I ≤ 2 ^ L)
    (hcap : ∀ i, (Fintype.card I : ℝ) * weightLaw (fun j => (2 : ℝ) ^ score j) i ≤ B) :
    let w := fun j => (2 : ℝ) ^ score j
    let q := iterate (transition w) uniformLaw (B * (2 * d + 9 * L))
    let η := (2 : ℝ) ^ (-(8 * (L : ℤ)))
    ∃ ν : I → ℝ, IsLaw ν ∧ (fun i => (1 - η) * q i + η * ν i) = weightLaw w := by
  let w := fun j => (2 : ℝ) ^ score j
  have hw (i : I) : 0 < w i := zpow_pos (by norm_num) _
  exact exact_mixture_of_pointwise (zpow_pos (by norm_num) _) _ _
    (iterate_isLaw _ _ (transition_rowStochastic w hw) uniformLaw_isLaw _) (weightLaw_isLaw w hw)
    (dyadic_run_pointwise score d L B hscore hcard hcap)

end RunLength

end MatrixComplexity.SoftmaxSampling.Metropolis
