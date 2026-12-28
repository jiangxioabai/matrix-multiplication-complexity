import MatrixComplexityLean.SoftmaxMetropolis

/-!
# Orthogonal vectors and score verification

This file formalizes the finite ternary row construction for greedy
decoding and the tagged binary row construction for sample-based
verification of a Max-IP gap. A verified high score is a one-sided
certificate. The additive Max-IP gap itself is an input to the latter
reduction.
-/

namespace MatrixComplexity.SoftmaxSampling.OV

open Metropolis
open scoped BigOperators

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

def bitInt (b : Bool) : ℤ := if b then 1 else 0

def dotInt {K : Type*} [Fintype K] (x y : K → ℤ) : ℤ := ∑ k, x k * y k

def overlap (x y : J → Bool) : ℤ := dotInt (bitInt ∘ x) (bitInt ∘ y)

def Orthogonal (x y : J → Bool) : Prop := overlap x y = 0

theorem overlap_nonneg (x y : J → Bool) : 0 ≤ overlap x y := by
  unfold overlap dotInt
  apply Finset.sum_nonneg
  intro j _
  cases hx : x j <;> cases hy : y j <;> simp [bitInt, hx, hy]

def padZeros {K L : Type*} (x : K → ℤ) : K ⊕ L → ℤ := Sum.elim x (fun _ => 0)

theorem dotInt_padZeros {K L : Type*} [Fintype K] [Fintype L] (x y : K → ℤ) :
    dotInt (padZeros (L := L) x) (padZeros (L := L) y) = dotInt x y := by
  simp [dotInt, padZeros, Fintype.sum_sum_type]

/-- Repeating coordinates multiplies the Max-IP scores exactly. -/
def repeatCoordinates (n : ℕ) (x : J → Bool) : Fin n × J → Bool := fun j => x j.2

theorem overlap_repeatCoordinates (n : ℕ) (x y : J → Bool) :
    overlap (repeatCoordinates n x) (repeatCoordinates n y) = (n : ℤ) * overlap x y := by
  simp [overlap, dotInt, repeatCoordinates, Fintype.sum_prod_type, Finset.sum_const, nsmul_eq_mul]

section Greedy

abbrev GreedyToken (I : Type*) := I × (Bool × Bool)

def greedyRow (X : I → J → Bool) (tok : GreedyToken I) : J ⊕ Fin 4 → ℤ
  | .inl j => if tok.2.1 || tok.2.2 then 0 else -bitInt (X tok.1 j)
  | .inr j => if tok.2.1 then -1 else if tok.2.2 then 0 else if j = 0 then 1 else 0

def greedyQuery (y : J → Bool) : J ⊕ Fin 4 → ℤ := Sum.elim (bitInt ∘ y) (fun _ => 1)

def greedyScore (X : I → J → Bool) (y : J → Bool) (tok : GreedyToken I) : ℤ :=
  if tok.2.1 then -4 else if tok.2.2 then 0 else 1 - overlap (X tok.1) y

theorem greedyRow_ternary (X : I → J → Bool) (tok : GreedyToken I) (j : J ⊕ Fin 4) :
    greedyRow X tok j = -1 ∨ greedyRow X tok j = 0 ∨ greedyRow X tok j = 1 := by
  rcases tok with ⟨i, a, b⟩
  cases j with
  | inl j => cases a <;> cases b <;> cases hx : X i j <;> simp [greedyRow, bitInt, hx]
  | inr j => cases a <;> cases b <;> by_cases h : j = 0 <;> simp [greedyRow, h]

theorem greedyQuery_binary (y : J → Bool) (j : J ⊕ Fin 4) :
    greedyQuery y j = 0 ∨ greedyQuery y j = 1 := by
  cases j with
  | inl j => cases h : y j <;> simp [greedyQuery, bitInt, h]
  | inr j => simp [greedyQuery]

theorem greedy_dot_eq (X : I → J → Bool) (y : J → Bool) (tok : GreedyToken I) :
    dotInt (greedyRow X tok) (greedyQuery y) = greedyScore X y tok := by
  rcases tok with ⟨i, a, b⟩
  unfold dotInt
  rw [Fintype.sum_sum_type]
  cases a <;> cases b <;>
    simp [greedyRow, greedyQuery, greedyScore, overlap, dotInt, neg_mul, Finset.sum_neg_distrib,
      Finset.sum_const, nsmul_eq_mul] <;> ring

theorem greedyScore_le_one (X : I → J → Bool) (y : J → Bool) (tok : GreedyToken I) :
    greedyScore X y tok ≤ 1 := by
  have h := overlap_nonneg (X tok.1) y
  rcases tok with ⟨i, a, b⟩
  cases a <;> cases b <;> simp [greedyScore] <;> omega

theorem greedyScore_eq_one_iff (X : I → J → Bool) (y : J → Bool) (tok : GreedyToken I) :
    greedyScore X y tok = 1 ↔ tok.2 = (false, false) ∧ Orthogonal (X tok.1) y := by
  rcases tok with ⟨i, a, b⟩
  cases a <;> cases b <;> simp [greedyScore, Orthogonal] <;> omega

theorem exists_greedy_score_one_iff (X : I → J → Bool) (y : J → Bool) :
    (∃ tok, dotInt (greedyRow X tok) (greedyQuery y) = 1) ↔ ∃ i, Orthogonal (X i) y := by
  constructor
  · rintro ⟨tok, h⟩
    rw [greedy_dot_eq] at h
    exact ⟨tok.1, ((greedyScore_eq_one_iff X y tok).mp h).2⟩
  · rintro ⟨i, hi⟩
    exact ⟨(i, false, false), (greedy_dot_eq X y _).trans ((greedyScore_eq_one_iff X y _).mpr ⟨rfl, hi⟩)⟩

theorem greedy_maximizer_decides (X : I → J → Bool) (y : J → Bool) (tok : GreedyToken I)
    (htok : ∀ u, dotInt (greedyRow X u) (greedyQuery y) ≤ dotInt (greedyRow X tok) (greedyQuery y)) :
    dotInt (greedyRow X tok) (greedyQuery y) = 1 ↔ ∃ i, Orthogonal (X i) y := by
  constructor
  · exact fun h => (exists_greedy_score_one_iff X y).mp ⟨tok, h⟩
  · intro h
    obtain ⟨u, hu⟩ := (exists_greedy_score_one_iff X y).mpr h
    have hle := htok u
    rw [hu, greedy_dot_eq] at hle
    rw [greedy_dot_eq]
    exact le_antisymm (greedyScore_le_one X y tok) hle

theorem greedy_no_max_zero [Nonempty I] (X : I → J → Bool) (y : J → Bool)
    (hno : ∀ i, ¬Orthogonal (X i) y) :
    (∀ tok, greedyScore X y tok ≤ 0) ∧ ∃ tok, greedyScore X y tok = 0 := by
  constructor
  · rintro ⟨i, a, b⟩
    have hn : overlap (X i) y ≠ 0 := hno i
    have hp : 0 < overlap (X i) y := lt_of_le_of_ne (overlap_nonneg (X i) y) hn.symm
    cases a <;> cases b <;> simp [greedyScore] <;> omega
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨(i, false, true), by simp [greedyScore]⟩

def greedyWeight (X : I → J → Bool) (y : J → Bool) (tok : GreedyToken I) : ℝ :=
  (2 : ℝ) ^ greedyScore X y tok

private theorem greedy_denominator_ge (X : I → J → Bool) (y : J → Bool) :
    (Fintype.card I : ℝ) ≤ ∑ tok, greedyWeight X y tok := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ _i : I, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have hz : greedyWeight X y (i, false, true) = 1 := by simp [greedyWeight, greedyScore]
      rw [← hz]
      exact Finset.single_le_sum
        (fun (c : Bool × Bool) _ => (zpow_pos (by norm_num : (0 : ℝ) < 2) (greedyScore X y (i, c))).le)
        (Finset.mem_univ (false, true))

theorem greedy_density_cap_eight [Nonempty I] (X : I → J → Bool) (y : J → Bool) (tok : GreedyToken I) :
    (Fintype.card (GreedyToken I) : ℝ) * weightLaw (greedyWeight X y) tok ≤ 8 := by
  have hI : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hZ := greedy_denominator_ge X y
  have hw : greedyWeight X y tok ≤ 2 := by
    simpa [greedyWeight] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (greedyScore_le_one X y tok)
  have hv : (Fintype.card (GreedyToken I) : ℝ) = 4 * (Fintype.card I : ℝ) := by
    simp [GreedyToken, Fintype.card_prod] <;> ring
  rw [hv, weightLaw, ← mul_div_assoc, div_le_iff₀ (hI.trans_le hZ)]
  calc
    _ ≤ 4 * (Fintype.card I : ℝ) * 2 := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = 8 * (Fintype.card I : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hZ (by norm_num)

def lowGreedyTokens : Finset (GreedyToken I) := Finset.univ.filter fun tok => tok.2.1 = true

theorem greedy_low_mass_le [Nonempty I] (X : I → J → Bool) (y : J → Bool) :
    ∑ tok ∈ (lowGreedyTokens : Finset (GreedyToken I)), weightLaw (greedyWeight X y) tok ≤ 1 / 8 := by
  have hI : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hZ := greedy_denominator_ge X y
  have hw : (∑ tok ∈ (lowGreedyTokens : Finset (GreedyToken I)), greedyWeight X y tok) =
      (Fintype.card I : ℝ) * (1 / 8) := by
    norm_num [lowGreedyTokens, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, greedyWeight,
      greedyScore, Finset.sum_const, nsmul_eq_mul, zpow_neg] <;> ring
  unfold weightLaw
  rw [← Finset.sum_div, hw, div_le_iff₀ (hI.trans_le hZ)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right hZ (by norm_num : (0 : ℝ) ≤ 1 / 8)

theorem greedy_low_uniform_mass [Nonempty I] :
    ∑ tok ∈ (lowGreedyTokens : Finset (GreedyToken I)), uniformLaw tok = 1 / 2 := by
  have hI : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [lowGreedyTokens, Finset.sum_filter, Fintype.sum_prod_type]
  norm_num [uniformLaw, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.card_prod, Fintype.card_bool, Finset.sum_const, nsmul_eq_mul] <;> field_simp [hI] <;> ring

theorem greedy_tv_far [Nonempty I] (X : I → J → Bool) (y : J → Bool) :
    3 / 8 ≤ tvDistance (weightLaw (greedyWeight X y)) uniformLaw := by
  have hp := weightLaw_isLaw (greedyWeight X y) (fun tok => zpow_pos (by norm_num) (greedyScore X y tok))
  have h := event_distance_le_tv _ _ hp uniformLaw_isLaw (lowGreedyTokens : Finset (GreedyToken I))
  rw [greedy_low_uniform_mass] at h
  have hsmall := greedy_low_mass_le X y
  have hsign : (∑ tok ∈ (lowGreedyTokens : Finset (GreedyToken I)), weightLaw (greedyWeight X y) tok) - 1 / 2 ≤ 0 := by
    linarith
  rw [abs_of_nonpos hsign] at h
  linarith

end Greedy

section Sampling

variable [DecidableEq I]

def taggedRow (X : I → J → Bool) {r : ℕ} (tok : TaggedToken I r) : J ⊕ Bool → ℤ :=
  Sum.elim (bitInt ∘ X tok.1) (fun _ => bitInt tok.2.2)

def taggedQuery (y : J → Bool) : J ⊕ Bool → ℤ := Sum.elim (bitInt ∘ y) (fun _ => 1)

def candidateScore (X : I → J → Bool) (y : J → Bool) (i : I) : ℤ := overlap (X i) y

theorem taggedRow_binary (X : I → J → Bool) {r : ℕ} (tok : TaggedToken I r) (j : J ⊕ Bool) :
    taggedRow X tok j = 0 ∨ taggedRow X tok j = 1 := by
  cases j with
  | inl j => cases h : X tok.1 j <;> simp [taggedRow, bitInt, h]
  | inr j => cases h : tok.2.2 <;> simp [taggedRow, bitInt, h]

theorem tagged_dot_eq (X : I → J → Bool) (y : J → Bool) {r : ℕ} (tok : TaggedToken I r) :
    dotInt (taggedRow X tok) (taggedQuery y) = candidateScore X y tok.1 + taggedOffset tok.2.2 := by
  rcases tok with ⟨i, c, t⟩
  cases t <;>
    simp [dotInt, Fintype.sum_sum_type, taggedRow, taggedQuery, candidateScore, overlap,
      Fintype.sum_bool, taggedOffset, bitInt] <;> ring

def taggedDotWeight (X : I → J → Bool) (y : J → Bool) {r : ℕ} (tok : TaggedToken I r) : ℝ :=
  (2 : ℝ) ^ dotInt (taggedRow X tok) (taggedQuery y)

theorem taggedDotWeight_eq (X : I → J → Bool) (y : J → Bool) {r : ℕ} :
    taggedDotWeight X y (r := r) = taggedWeight (fun i => (2 : ℝ) ^ candidateScore X y i) := by
  funext tok
  rw [taggedDotWeight, tagged_dot_eq, scoreWeight_taggedOffset, taggedWeight]

def projectLaw {r : ℕ} (q : TaggedToken I r → ℝ) (i : I) : ℝ := ∑ c : Fin r × Bool, q (i, c)

def pullbackEvent {r : ℕ} (E : Finset I) : Finset (TaggedToken I r) :=
  Finset.univ.filter fun tok => tok.1 ∈ E

theorem pullbackEvent_mass {r : ℕ} (E : Finset I) (q : TaggedToken I r → ℝ) :
    ∑ tok ∈ pullbackEvent (r := r) E, q tok = ∑ i ∈ E, projectLaw q i := by
  have hE : Finset.univ.filter (· ∈ E) = E := by ext i; simp
  rw [← hE]
  simp only [pullbackEvent, Finset.mem_filter, Finset.mem_univ, true_and, Finset.sum_filter,
    Fintype.sum_prod_type, projectLaw]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ E <;> simp [hi]

theorem projectLaw_taggedDot {r : ℕ} (hr : 0 < r) (X : I → J → Bool) (y : J → Bool) :
    projectLaw (weightLaw (taggedDotWeight X y (r := r))) =
      weightLaw (fun i => (2 : ℝ) ^ candidateScore X y i) := by
  rw [taggedDotWeight_eq]
  exact funext fun i => sum_taggedLaw_at_candidate _ hr i

theorem taggedDotDensity_cap {r : ℕ} (hr : 0 < r) (X : I → J → Bool) (y : J → Bool) (tok : TaggedToken I r) :
    (Fintype.card (TaggedToken I r) : ℝ) * weightLaw (taggedDotWeight X y) tok ≤
      (8 / 5) * (Fintype.card I : ℝ) := by
  rw [taggedDotWeight_eq]
  have hp := taggedLaw_atom_le (fun i => (2 : ℝ) ^ candidateScore X y i)
    (fun _ => zpow_nonneg (by norm_num) _) hr tok
  have hcast : (Fintype.card (TaggedToken I r) : ℝ) = (Fintype.card I : ℝ) * r * 2 := by
    simp [TaggedToken, Fintype.card_prod] <;> ring
  rw [hcast]
  calc
    _ ≤ (Fintype.card I : ℝ) * r * 2 * (4 / (5 * (r : ℝ))) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by field_simp [(Nat.cast_ne_zero.mpr hr.ne' : (r : ℝ) ≠ 0)] <;> ring

theorem tagged_minEntropy [Nonempty I] {r : ℕ} (hr : 0 < r) (X : I → J → Bool) (y : J → Bool)
    (α : ℝ) (hrep : (Fintype.card (TaggedToken I r) : ℝ) ^ α ≤ r) (tok : TaggedToken I r) :
    weightLaw (taggedDotWeight X y) tok ≤ (Fintype.card (TaggedToken I r) : ℝ) ^ (-α) := by
  letI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hV : 0 < (Fintype.card (TaggedToken I r) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [taggedDotWeight_eq]
  calc
    _ ≤ 4 / (5 * (r : ℝ)) :=
      taggedLaw_atom_le (fun i => (2 : ℝ) ^ candidateScore X y i) (fun _ => zpow_nonneg (by norm_num) _) hr tok
    _ ≤ 1 / (r : ℝ) := (div_le_div_iff₀ (by positivity) hr').mpr (by nlinarith)
    _ ≤ 1 / ((Fintype.card (TaggedToken I r) : ℝ) ^ α) :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos hV α) hrep
    _ = _ := by rw [Real.rpow_neg hV.le, one_div]

private theorem sum_trueTag {r : ℕ} (q : TaggedToken I r → ℝ) :
    ∑ tok ∈ Finset.univ.filter (fun tok : TaggedToken I r => tok.2.2 = true), q tok =
      ∑ i, ∑ c : Fin r, q (i, c, true) := by
  simp [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]

theorem tagged_tv_far [Nonempty I] {r : ℕ} (hr : 0 < r) (X : I → J → Bool) (y : J → Bool) :
    3 / 10 ≤ tvDistance (weightLaw (taggedDotWeight X y (r := r))) uniformLaw := by
  letI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let w (i : I) := (2 : ℝ) ^ candidateScore X y i
  have hw (i : I) : 0 < w i := zpow_pos (by norm_num) _
  obtain ⟨i⟩ := ‹Nonempty I›
  have hn : 0 < ∑ i, w i :=
    (hw i).trans_le (Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ i))
  have h1 := taggedLaw_highTag_event_difference w hr hn.ne'
  have hp := weightLaw_isLaw (taggedDotWeight X y (r := r))
    (fun tok => zpow_pos (by norm_num) (dotInt (taggedRow X tok) (taggedQuery y)))
  have h := event_distance_le_tv _ _ hp uniformLaw_isLaw
    (Finset.univ.filter (fun tok : TaggedToken I r => tok.2.2 = true))
  simp only [sum_trueTag, taggedDotWeight_eq, uniformLaw, one_div] at h
  change |(∑ i, ∑ c : Fin r, weightLaw (taggedWeight w) (i, c, true)) -
    ∑ _ : I, ∑ _ : Fin r, (Fintype.card (TaggedToken I r) : ℝ)⁻¹| ≤ _ at h
  rw [h1] at h
  rw [taggedDotWeight_eq]
  exact h

theorem taggedDotEvent_distance {r : ℕ} (hr : 0 < r) (X : I → J → Bool) (y : J → Bool)
    (q : TaggedToken I r → ℝ) (hq : IsLaw q) (τ : ℝ)
    (hTV : tvDistance q (weightLaw (taggedDotWeight X y)) ≤ τ) (E : Finset I) :
    |(∑ i ∈ E, projectLaw q i) - ∑ i ∈ E, weightLaw (fun j => (2 : ℝ) ^ candidateScore X y j) i| ≤ τ := by
  letI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  by_cases hI : Nonempty I
  · letI : Nonempty I := hI
    have hp := weightLaw_isLaw (taggedDotWeight X y (r := r))
      (fun tok => zpow_pos (by norm_num) (dotInt (taggedRow X tok) (taggedQuery y)))
    have h := (event_distance_le_tv _ _ hq hp (pullbackEvent (r := r) E)).trans hTV
    simpa only [pullbackEvent_mass, projectLaw_taggedDot hr X y] using h
  · have hE : E = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun i _ => hI ⟨i⟩
    have hτ : 0 ≤ τ := (tvDistance_nonneg _ _).trans hTV
    simpa [hE] using hτ

/-- A positive Max-IP instance has a fixed sampled query with a
verifiably high score except for the low-score tail and the TV error. -/
theorem tagged_reject_mass_le {r : ℕ} (hr : 0 < r)
    (X : I → J → Bool) (y : J → Bool) (q : TaggedToken I r → ℝ) (hq : IsLaw q)
    (τ : ℝ) (hTV : tvDistance q (weightLaw (taggedDotWeight X y)) ≤ τ)
    (reference : I) (gap : ℕ) :
    (∑ tok ∈ pullbackEvent (r := r)
      (Finset.univ.filter (fun i => candidateScore X y i ≤ candidateScore X y reference - (gap : ℤ))), q tok) ≤
      (Fintype.card I : ℝ) * (2 : ℝ) ^ (-(gap : ℤ)) + τ := by
  rw [pullbackEvent_mass]
  exact lowScoreMass_le_of_event_distance (candidateScore X y) reference gap (projectLaw q) τ
    (taggedDotEvent_distance hr X y q hq τ hTV)

def acceptEvent (X : I → J → Bool) (y : J → Bool) (threshold : ℤ) : Finset I :=
  Finset.univ.filter fun i => threshold < candidateScore X y i

theorem no_certificate {r : ℕ} (X : I → J → Bool) (y : J → Bool) (threshold : ℤ)
    (hno : ∀ i, candidateScore X y i ≤ threshold) (q : TaggedToken I r → ℝ) :
    ∑ tok ∈ pullbackEvent (r := r) (acceptEvent X y threshold), q tok = 0 := by
  have h : acceptEvent X y threshold = ∅ := by
    ext i
    simp [acceptEvent, not_lt_of_ge (hno i)]
  simp [h, pullbackEvent]

theorem yes_certificate {r : ℕ} (hr : 0 < r) (X : I → J → Bool) (y : J → Bool)
    (q : TaggedToken I r → ℝ) (hq : IsLaw q) (τ θ : ℝ)
    (hTV : tvDistance q (weightLaw (taggedDotWeight X y)) ≤ τ)
    (threshold : ℤ) (reference : I) (gap : ℕ)
    (href : threshold ≤ candidateScore X y reference - (gap : ℤ))
    (htail : (Fintype.card I : ℝ) * (2 : ℝ) ^ (-(gap : ℤ)) ≤ θ) :
    1 - τ - θ ≤ ∑ tok ∈ pullbackEvent (r := r) (acceptEvent X y threshold), q tok := by
  let bad := Finset.univ.filter fun tok : TaggedToken I r => candidateScore X y tok.1 ≤ threshold
  let fail := pullbackEvent (r := r)
    (Finset.univ.filter fun i => candidateScore X y i ≤ candidateScore X y reference - (gap : ℤ))
  have hsub : bad ⊆ fail := by
    intro t ht
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [fail, pullbackEvent, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ht.trans href
  have hbound : (∑ tok ∈ bad, q tok) ≤ θ + τ :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hq.1 i)).trans
      ((tagged_reject_mass_le hr X y q hq τ hTV reference gap).trans (add_le_add_left htail τ))
  have hgood : pullbackEvent (r := r) (acceptEvent X y threshold) =
      Finset.univ.filter (fun t : TaggedToken I r => ¬candidateScore X y t.1 ≤ threshold) := by
    ext t
    simp [pullbackEvent, acceptEvent]
  have hsum : (∑ tok ∈ bad, q tok) + (∑ tok ∈ pullbackEvent (r := r) (acceptEvent X y threshold), q tok) = 1 := by
    rw [hgood]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : TaggedToken I r => candidateScore X y t.1 ≤ threshold) q).trans hq.2
  linarith

end Sampling

/-- An external distributed-PCP construction supplies this finite
Max-IP instance family. The two quantified alternatives are the only
gap properties needed by the sampled verifier. -/
structure MaxIPGapFamily {I' : Type*} (A K : Type*) [Fintype K]
    (X : I → J → Bool) (Y : I' → J → Bool) where
  left : A → I → K → Bool
  right : A → I' → K → Bool
  low : ℤ
  high : ℤ
  yes_gap : (∃ i j, Orthogonal (X i) (Y j)) → ∃ a i j, high ≤ overlap (left a i) (right a j)
  no_gap : (¬∃ i j, Orthogonal (X i) (Y j)) → ∀ a i j, overlap (left a i) (right a j) ≤ low

section GapVerifier

variable [DecidableEq I] {I' A K : Type*} [Fintype K]
variable {X : I → J → Bool} {Y : I' → J → Bool}

theorem exists_logarithmic_dyadic_tail (L : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (hI : Fintype.card I ≤ 2 ^ L) :
    ∃ offset : ℕ, (Fintype.card I : ℝ) * (2 : ℝ) ^ (-((L + offset : ℕ) : ℤ)) ≤ θ := by
  obtain ⟨offset, hoffset⟩ := exists_pow_lt_of_lt_one hθ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨offset, ?_⟩
  have hI' : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hI
  calc
    _ ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (-((L + offset : ℕ) : ℤ)) :=
      mul_le_mul_of_nonneg_right hI' (zpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (-(offset : ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      omega
    _ = (1 / 2 : ℝ) ^ offset := by rw [zpow_neg, zpow_natCast, one_div_pow, one_div]
    _ ≤ _ := hoffset.le

/-- The reduction checks the candidate score, so an arbitrary
sampler can never manufacture a certificate in a negative instance.
A designated query in a positive instance certifies with constant
probability when the repeated gap exceeds the logarithmic tail scale. -/
theorem MaxIPGapFamily.sample_verifier (F : MaxIPGapFamily A K X Y)
    (repeatCount r gap : ℕ) (hr : 0 < r) (τ θ : ℝ)
    (hgap : (gap : ℤ) ≤ (repeatCount : ℤ) * (F.high - F.low))
    (htail : (Fintype.card I : ℝ) * (2 : ℝ) ^ (-(gap : ℤ)) ≤ θ)
    (q : A → I' → TaggedToken I r → ℝ) (hq : ∀ a j, IsLaw (q a j))
    (hTV : ∀ a j,
      tvDistance (q a j) (weightLaw (taggedDotWeight (fun i => repeatCoordinates repeatCount (F.left a i))
        (repeatCoordinates repeatCount (F.right a j)))) ≤ τ) :
    let checked (a : A) (j : I') :=
      ∑ tok ∈ pullbackEvent (r := r)
        (acceptEvent (fun i => repeatCoordinates repeatCount (F.left a i))
          (repeatCoordinates repeatCount (F.right a j)) ((repeatCount : ℤ) * F.low)), q a j tok
    ((¬∃ i j, Orthogonal (X i) (Y j)) → ∀ a j, checked a j = 0) ∧
      ((∃ i j, Orthogonal (X i) (Y j)) → ∃ a j, 1 - τ - θ ≤ checked a j) := by
  dsimp only
  constructor
  · intro h a j
    apply no_certificate
    intro i
    rw [candidateScore, overlap_repeatCoordinates]
    exact mul_le_mul_of_nonneg_left (F.no_gap h a i j) (by positivity)
  · intro h
    obtain ⟨a, i, j, hi⟩ := F.yes_gap h
    refine ⟨a, j, yes_certificate hr _ _ (q a j) (hq a j) τ θ (hTV a j) _ i gap ?_ htail⟩
    rw [candidateScore, overlap_repeatCoordinates]
    have hm := mul_le_mul_of_nonneg_left hi (by positivity : (0 : ℤ) ≤ repeatCount)
    rw [mul_sub] at hgap
    omega

end GapVerifier

end

end MatrixComplexity.SoftmaxSampling.OV
