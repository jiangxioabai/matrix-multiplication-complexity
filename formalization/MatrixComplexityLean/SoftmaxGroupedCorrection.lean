import MatrixComplexityLean.SoftmaxMetropolis
import Mathlib.Data.Int.Interval

/-!
# Exact Metropolis correction on score groups

Aggregate the chain by equal scores. The grouped transition only uses
the score and multiplicity of each group. A token law constant within
each group can be recovered from the grouped law by uniform sampling
inside the group.
-/

noncomputable section

namespace MatrixComplexity.SoftmaxSampling.Metropolis.Grouped

open scoped BigOperators

variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]

def fiber (group : I → G) (g : G) : Finset I := Finset.univ.filter fun i => group i = g

def groupSize (group : I → G) (g : G) : ℕ := (fiber group g).card

def mass (group : I → G) (q : I → ℝ) (g : G) : ℝ := ∑ i ∈ fiber group g, q i

@[simp] theorem mem_fiber (group : I → G) (g : G) (i : I) : i ∈ fiber group g ↔ group i = g := by
  simp [fiber]

theorem sum_fibers {A : Type*} [AddCommMonoid A] (group : I → G) (f : I → A) :
    ∑ g, ∑ i ∈ fiber group g, f i = ∑ i, f i := by
  classical
  simp only [fiber, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (group i)]
  · simp
  · intro g _ hg
    simp [hg.symm]
  · simp

theorem mass_isLaw (group : I → G) (q : I → ℝ) (hq : IsLaw q) : IsLaw (mass group q) :=
  ⟨fun g => Finset.sum_nonneg (fun i _ => hq.1 i), (sum_fibers group q).trans hq.2⟩

private theorem sum_mul_group (group : I → G) (q : I → ℝ) (f : G → ℝ) :
    ∑ i, q i * f (group i) = ∑ g, mass group q g * f g := by
  rw [← sum_fibers group (fun i => q i * f (group i))]
  apply Finset.sum_congr rfl
  intro g _
  rw [mass, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(mem_fiber group g i).mp hi]

def tokenWeight (group : I → G) (weight : G → ℝ) (i : I) : ℝ := weight (group i)

def groupedAccepted (group : I → G) (weight : G → ℝ) (a b : G) : ℝ :=
  (groupSize group b : ℝ) * (min 1 (weight b / weight a) / Fintype.card I)

/-- Compute the row directly from the group sizes and weight ratios. -/
def groupedTransition (group : I → G) (weight : G → ℝ) (a b : G) : ℝ :=
  groupedAccepted group weight a b + if a = b then 1 - ∑ g, groupedAccepted group weight a g else 0

private theorem sum_accepted_fiber (group : I → G) (weight : G → ℝ) (i : I) (b : G) :
    ∑ j ∈ fiber group b, accepted (tokenWeight group weight) i j = groupedAccepted group weight (group i) b := by
  calc
    _ = ∑ _j ∈ fiber group b, min 1 (weight b / weight (group i)) / (Fintype.card I : ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [accepted, tokenWeight, (mem_fiber group b j).mp hj]
    _ = _ := by simp [groupedAccepted, groupSize, Finset.sum_const, nsmul_eq_mul]

section Transition

variable [DecidableEq I]

private theorem sum_rejection_fiber (group : I → G) (i : I) (b : G) (r : ℝ) :
    (∑ j ∈ fiber group b, if j = i then r else 0) = if group i = b then r else 0 := by
  by_cases h : group i = b
  · rw [if_pos h, Finset.sum_eq_single_of_mem i ((mem_fiber group b i).mpr h)]
    · simp
    · intro j _ hj
      simp [hj]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : j ≠ i := by
      intro he
      subst j
      exact h ((mem_fiber group b i).mp hj)
    simp [hne]

/-- Strong lumpability. The total transition into a given group only
depends on the source group. -/
theorem transition_fiber (group : I → G) (weight : G → ℝ) (i : I) (b : G) :
    ∑ j ∈ fiber group b, transition (tokenWeight group weight) i j =
      groupedTransition group weight (group i) b := by
  have ha : ∑ j, accepted (tokenWeight group weight) i j = ∑ g, groupedAccepted group weight (group i) g :=
    (sum_fibers group _).symm.trans (Finset.sum_congr rfl (fun g _ => sum_accepted_fiber group weight i g))
  simp only [transition, Finset.sum_add_distrib, sum_accepted_fiber, sum_rejection_fiber, groupedTransition, ha]

theorem groupedTransition_rowStochastic [Nonempty I] (group : I → G) (hgroup : Function.Surjective group)
    (weight : G → ℝ) (hw : ∀ a, 0 < weight a) : RowStochastic (groupedTransition group weight) := by
  intro a
  obtain ⟨i, rfl⟩ := hgroup a
  have hrow := transition_rowStochastic (tokenWeight group weight) (fun i => hw (group i)) i
  refine ⟨?_, ?_⟩
  · intro b
    rw [← transition_fiber group weight i b]
    exact Finset.sum_nonneg (fun j _ => hrow.1 j)
  · simp_rw [← transition_fiber group weight i]
    exact (sum_fibers group _).trans hrow.2

theorem mass_propagate (group : I → G) (weight : G → ℝ) (q : I → ℝ) :
    mass group (propagate q (transition (tokenWeight group weight))) =
      propagate (mass group q) (groupedTransition group weight) := by
  funext b
  calc
    _ = ∑ i, ∑ j ∈ fiber group b, q i * transition (tokenWeight group weight) i j := by
      unfold mass propagate
      exact Finset.sum_comm
    _ = ∑ i, q i * groupedTransition group weight (group i) b := by
      simp_rw [← Finset.mul_sum, transition_fiber]
    _ = _ := sum_mul_group group q (fun a => groupedTransition group weight a b)

def initial (group : I → G) (g : G) : ℝ := (groupSize group g : ℝ) / Fintype.card I

theorem mass_uniform (group : I → G) : mass group (uniformLaw : I → ℝ) = initial group := by
  funext g
  simp [mass, uniformLaw, initial, groupSize, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

def endpoint (group : I → G) (weight : G → ℝ) (t : ℕ) : G → ℝ :=
  iterate (groupedTransition group weight) (initial group) t

theorem mass_iterate (group : I → G) (weight : G → ℝ) (t : ℕ) :
    mass group (iterate (transition (tokenWeight group weight)) uniformLaw t) = endpoint group weight t := by
  induction t with
  | zero => exact mass_uniform group
  | succ t ih =>
    simp only [iterate, mass_propagate, ih, endpoint]

def ConstantOnFibers (group : I → G) (q : I → ℝ) : Prop := ∀ i j, group i = group j → q i = q j

private theorem propagate_transition_formula (weight : I → ℝ) (q : I → ℝ) (j : I) :
    propagate q (transition weight) j =
      (∑ i, q i * accepted weight i j) + q j * (1 - ∑ k, accepted weight j k) := by
  have hd : (∑ i, q i * (if j = i then 1 - ∑ k, accepted weight i k else 0)) =
      q j * (1 - ∑ k, accepted weight j k) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi.symm]
    · simp
  simp only [propagate, transition, mul_add, Finset.sum_add_distrib, hd]

theorem propagate_constantOnFibers (group : I → G) (weight : G → ℝ) (q : I → ℝ)
    (hq : ConstantOnFibers group q) : ConstantOnFibers group (propagate q (transition (tokenWeight group weight))) := by
  intro i j h
  simp [propagate_transition_formula, accepted, tokenWeight, h, hq i j h]

theorem iterate_constantOnFibers (group : I → G) (weight : G → ℝ) (t : ℕ) :
    ConstantOnFibers group (iterate (transition (tokenWeight group weight)) uniformLaw t) := by
  induction t with
  | zero => exact fun _ _ _ => rfl
  | succ t ih => exact propagate_constantOnFibers group weight _ ih

theorem atom_eq_mass_div_size (group : I → G) (q : I → ℝ) (hq : ConstantOnFibers group q) (i : I) :
    q i = mass group q (group i) / (groupSize group (group i) : ℝ) := by
  have hs : (groupSize group (group i) : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, (mem_fiber group (group i) i).mpr rfl⟩).ne'
  have hv : mass group q (group i) = (groupSize group (group i) : ℝ) * q i := by
    calc
      _ = ∑ _j ∈ fiber group (group i), q i := Finset.sum_congr rfl
        (fun j hj => hq j i ((mem_fiber group (group i) j).mp hj))
      _ = _ := by simp [groupSize, Finset.sum_const, nsmul_eq_mul]
  rw [hv]
  field_simp [hs] <;> ring

def normalizer (group : I → G) (weight : G → ℝ) : ℝ := ∑ g, (groupSize group g : ℝ) * weight g

theorem normalizer_eq (group : I → G) (weight : G → ℝ) : ∑ i, tokenWeight group weight i = normalizer group weight := by
  unfold normalizer
  rw [← sum_fibers group (tokenWeight group weight)]
  apply Finset.sum_congr rfl
  intro g _
  calc
    _ = ∑ _i ∈ fiber group g, weight g := Finset.sum_congr rfl
      (fun i hi => congrArg weight ((mem_fiber group g i).mp hi))
    _ = _ := by simp [groupSize, Finset.sum_const, nsmul_eq_mul]

def target (group : I → G) (weight : G → ℝ) (g : G) : ℝ :=
  (groupSize group g : ℝ) * weight g / normalizer group weight

theorem mass_target (group : I → G) (weight : G → ℝ) :
    mass group (weightLaw (tokenWeight group weight)) = target group weight := by
  funext g
  unfold mass weightLaw target
  rw [← Finset.sum_div, normalizer_eq]
  congr 1
  calc
    _ = ∑ _i ∈ fiber group g, weight g := Finset.sum_congr rfl
      (fun i hi => congrArg weight ((mem_fiber group g i).mp hi))
    _ = _ := by simp [groupSize, Finset.sum_const, nsmul_eq_mul]

def groupCorrection (group : I → G) (weight : G → ℝ) (η : ℝ) (t : ℕ) : G → ℝ :=
  correctionLaw η (endpoint group weight t) (target group weight)

def reconstructedCorrection (group : I → G) (weight : G → ℝ) (η : ℝ) (t : ℕ) (i : I) : ℝ :=
  groupCorrection group weight η t (group i) / groupSize group (group i)

private theorem mass_correctionLaw (group : I → G) (η : ℝ) (q p : I → ℝ) :
    mass group (correctionLaw η q p) = correctionLaw η (mass group q) (mass group p) := by
  funext g
  simp only [mass, correctionLaw, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem mass_endpoint_correction (group : I → G) (weight : G → ℝ) (η : ℝ) (t : ℕ) :
    mass group (correctionLaw η (iterate (transition (tokenWeight group weight)) uniformLaw t)
      (weightLaw (tokenWeight group weight))) = groupCorrection group weight η t := by
  rw [mass_correctionLaw, mass_iterate, mass_target, groupCorrection]

/-- The grouped recurrence and the grouped normalizer recover every
correction probability, without forming a token-by-token matrix. -/
theorem reconstructedCorrection_eq (group : I → G) (weight : G → ℝ) (η : ℝ) (t : ℕ) :
    reconstructedCorrection group weight η t =
      correctionLaw η (iterate (transition (tokenWeight group weight)) uniformLaw t)
        (weightLaw (tokenWeight group weight)) := by
  let q := iterate (transition (tokenWeight group weight)) uniformLaw t
  let p := weightLaw (tokenWeight group weight)
  have hq : ConstantOnFibers group q := iterate_constantOnFibers group weight t
  have hp : ConstantOnFibers group p := by
    intro i j h
    simp [p, weightLaw, tokenWeight, h]
  have h : ConstantOnFibers group (correctionLaw η q p) := by
    intro i j h
    simp [correctionLaw, hq i j h, hp i j h]
  funext i
  change groupCorrection group weight η t (group i) / groupSize group (group i) = correctionLaw η q p i
  rw [← mass_endpoint_correction]
  exact (atom_eq_mass_div_size group (correctionLaw η q p) h i).symm

end Transition

section Dyadic

variable [Nonempty I]

def scoreWeight (score : G → ℤ) (g : G) : ℝ := (2 : ℝ) ^ score g

def transitionScale (I : Type*) [Fintype I] (d : ℕ) : ℕ := Fintype.card I * 2 ^ (2 * d)

def acceptedNumerator (group : I → G) (score : G → ℤ) (d : ℕ) (a b : G) : ℕ :=
  groupSize group b * 2 ^ (2 * (d : ℤ) + min 0 (score b - score a)).toNat

def transitionNumerator (group : I → G) (score : G → ℤ) (d : ℕ) (a b : G) : ℕ :=
  acceptedNumerator group score d a b +
    if a = b then transitionScale I d - ∑ g, acceptedNumerator group score d a g else 0

private theorem scale_pos (d : ℕ) : 0 < transitionScale I d :=
  Nat.mul_pos Fintype.card_pos (pow_pos (by decide) _)

private theorem sum_groupSize (group : I → G) : ∑ g, groupSize group g = Fintype.card I := by
  simpa [groupSize] using sum_fibers group (fun _ => (1 : ℕ))

private theorem accepted_sum_le_one (group : I → G) (weight : G → ℝ) (a : G) :
    ∑ g, groupedAccepted group weight a g ≤ 1 := by
  have hV : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ ≤ ∑ g, (groupSize group g : ℝ) * (1 / (Fintype.card I : ℝ)) := by
      apply Finset.sum_le_sum
      intro g _
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact div_le_div_of_nonneg_right (min_le_left _ _) hV.le
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_groupSize group]
      field_simp [hV.ne']

private theorem min_one_zpow_two (z : ℤ) : min (1 : ℝ) ((2 : ℝ) ^ z) = (2 : ℝ) ^ min 0 z := by
  by_cases h : z ≤ 0
  · have hz : (2 : ℝ) ^ z ≤ 1 := by
      simpa only [zpow_zero] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h
    rw [min_eq_right hz, min_eq_right h]
  · have hz : 0 ≤ z := le_of_lt (lt_of_not_ge h)
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ z := by
      simpa only [zpow_zero] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hz
    rw [min_eq_left h1, min_eq_left hz, zpow_zero]

private theorem zpow_eq_cast_pow_of_nonneg (z : ℤ) (hz : 0 ≤ z) :
    (2 : ℝ) ^ z = ((2 ^ z.toNat : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg hz]

/-- The accepted group weights have a common integer scale. -/
theorem acceptedNumerator_eq (group : I → G) (score : G → ℤ) (d : ℕ)
    (hscore : ∀ g, -(d : ℤ) ≤ score g ∧ score g ≤ (d : ℤ)) (a b : G) :
    (acceptedNumerator group score d a b : ℝ) =
      (transitionScale I d : ℝ) * groupedAccepted group (scoreWeight score) a b := by
  let z := score b - score a
  have hV : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hz : 0 ≤ 2 * (d : ℤ) + min 0 z := by
    have hh := (hscore a).2
    have hl := (hscore b).1
    by_cases h : z ≤ 0
    · rw [min_eq_right h]
      dsimp [z]
      omega
    · rw [min_eq_left (le_of_lt (lt_of_not_ge h))]
      omega
  have hpow : (2 : ℝ) ^ (2 * (d : ℤ)) = (2 : ℝ) ^ (2 * d) := by
    rw [← zpow_natCast]
    congr 1
  calc
    _ = (groupSize group b : ℝ) * (2 : ℝ) ^ (2 * (d : ℤ) + min 0 z) := by
      simp only [acceptedNumerator, Nat.cast_mul, z, zpow_eq_cast_pow_of_nonneg _ hz]
    _ = (groupSize group b : ℝ) * ((2 : ℝ) ^ (2 * d) * min 1 ((2 : ℝ) ^ z)) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hpow, min_one_zpow_two]
    _ = _ := by
      unfold transitionScale groupedAccepted scoreWeight
      rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      change (groupSize group b : ℝ) * ((2 : ℝ) ^ (2 * d) * min 1 ((2 : ℝ) ^ z)) =
        ((Fintype.card I : ℝ) * (2 : ℝ) ^ (2 * d)) *
          ((groupSize group b : ℝ) * (min 1 ((2 : ℝ) ^ z) / Fintype.card I))
      field_simp [hV] <;> ring

theorem transitionNumerator_eq (group : I → G) (score : G → ℤ) (d : ℕ)
    (hscore : ∀ g, -(d : ℤ) ≤ score g ∧ score g ≤ (d : ℤ)) (a b : G) :
    (transitionNumerator group score d a b : ℝ) =
      (transitionScale I d : ℝ) * groupedTransition group (scoreWeight score) a b := by
  have hacc (g : G) := acceptedNumerator_eq group score d hscore a g
  have hs : ((∑ g, acceptedNumerator group score d a g : ℕ) : ℝ) =
      (transitionScale I d : ℝ) * ∑ g, groupedAccepted group (scoreWeight score) a g := by
    rw [Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun g _ => hacc g)
  have hc : ∑ g, acceptedNumerator group score d a g ≤ transitionScale I d := by
    have hr : ((∑ g, acceptedNumerator group score d a g : ℕ) : ℝ) ≤ (transitionScale I d : ℝ) := by
      rw [hs]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (accepted_sum_le_one group (scoreWeight score) a)
          (Nat.cast_nonneg (α := ℝ) (transitionScale I d))
    exact_mod_cast hr
  by_cases h : a = b
  · unfold transitionNumerator groupedTransition
    rw [if_pos h, if_pos h, Nat.cast_add, Nat.cast_sub hc, hacc, hs]
    ring
  · simpa [transitionNumerator, groupedTransition, h] using hacc b

/-- The grouped iteration is computed by finite sums of products of
natural numbers. Its common denominator stays explicit at every step. -/
def endpointNumerator (group : I → G) (score : G → ℤ) (d : ℕ) : ℕ → G → ℕ
  | 0 => groupSize group
  | t + 1 => fun b => ∑ a, endpointNumerator group score d t a * transitionNumerator group score d a b

def endpointDenominator (I : Type*) [Fintype I] (d t : ℕ) : ℕ :=
  Fintype.card I * (transitionScale I d) ^ t

theorem endpoint_eq_integer_ratio (group : I → G) (score : G → ℤ) (d : ℕ)
    (hscore : ∀ g, -(d : ℤ) ≤ score g ∧ score g ≤ (d : ℤ)) (t : ℕ) (b : G) :
    endpoint group (scoreWeight score) t b =
      (endpointNumerator group score d t b : ℝ) / endpointDenominator I d t := by
  have hS : 0 < (transitionScale I d : ℝ) := Nat.cast_pos.mpr (scale_pos d)
  have hT (a b : G) : groupedTransition group (scoreWeight score) a b =
      (transitionNumerator group score d a b : ℝ) / transitionScale I d := by
    apply (eq_div_iff hS.ne').mpr
    rw [transitionNumerator_eq group score d hscore, mul_comm]
  induction t generalizing b with
  | zero => simp [endpoint, iterate, initial, endpointNumerator, endpointDenominator]
  | succ t ih =>
    change (∑ a, endpoint group (scoreWeight score) t a * groupedTransition group (scoreWeight score) a b) =
      ((∑ a, endpointNumerator group score d t a * transitionNumerator group score d a b : ℕ) : ℝ) /
        endpointDenominator I d (t + 1)
    simp_rw [ih, hT, div_mul_div_comm]
    rw [← Finset.sum_div, Nat.cast_sum]
    simp only [Nat.cast_mul, endpointDenominator, Nat.cast_pow, pow_succ, mul_assoc]

def weightNumerator (score : G → ℤ) (d : ℕ) (a : G) : ℕ := 2 ^ (score a + (d : ℤ)).toNat
def normalizerNumerator (group : I → G) (score : G → ℤ) (d : ℕ) : ℕ :=
  ∑ g, groupSize group g * weightNumerator score d g

theorem weightNumerator_eq (score : G → ℤ) (d : ℕ) (a : G) (h : -(d : ℤ) ≤ score a) :
    (weightNumerator score d a : ℝ) = scoreWeight score a * (2 : ℝ) ^ d := by
  unfold weightNumerator scoreWeight
  rw [← zpow_eq_cast_pow_of_nonneg _ (by omega), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]

theorem normalizerNumerator_eq (group : I → G) (score : G → ℤ) (d : ℕ)
    (h : ∀ a, -(d : ℤ) ≤ score a) :
    (normalizerNumerator group score d : ℝ) = normalizer group (scoreWeight score) * (2 : ℝ) ^ d := by
  unfold normalizerNumerator normalizer
  rw [Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Nat.cast_mul, weightNumerator_eq score d a (h a), mul_assoc]

/-- The group target law also has a single integer denominator. -/
theorem target_eq_integer_ratio (group : I → G) (score : G → ℤ) (d : ℕ)
    (h : ∀ a, -(d : ℤ) ≤ score a) (a : G) :
    target group (scoreWeight score) a =
      ((groupSize group a * weightNumerator score d a : ℕ) : ℝ) / normalizerNumerator group score d := by
  rw [Nat.cast_mul, weightNumerator_eq score d a (h a), normalizerNumerator_eq group score d h]
  unfold target
  rw [← mul_assoc, mul_div_mul_right _ _ (pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0))]

def correctionNumerator (group : I → G) (score : G → ℤ) (d t s : ℕ) (a : G) : ℕ :=
  2 ^ s * groupSize group a * weightNumerator score d a * endpointDenominator I d t -
    (2 ^ s - 1) * endpointNumerator group score d t a * normalizerNumerator group score d

def correctionDenominator (group : I → G) (score : G → ℤ) (d t : ℕ) : ℕ :=
  normalizerNumerator group score d * endpointDenominator I d t

private theorem normalizerNumerator_pos (group : I → G) (score : G → ℤ) (d : ℕ) :
    0 < normalizerNumerator group score d := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hg : 0 < groupSize group (group i) :=
    Finset.card_pos.mpr ⟨i, (mem_fiber group (group i) i).mpr rfl⟩
  have hw : 0 < weightNumerator score d (group i) := by unfold weightNumerator; positivity
  exact (Nat.mul_pos hg hw).trans_le (Finset.single_le_sum
    (f := fun a => groupSize group a * weightNumerator score d a) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (group i)))

/-- Pointwise domination justifies natural-number subtraction in the
rare correction branch. -/
theorem groupCorrection_eq_integer_ratio (group : I → G) (score : G → ℤ) (d t s : ℕ)
    (hscore : ∀ g, -(d : ℤ) ≤ score g ∧ score g ≤ (d : ℤ)) (a : G)
    (hdom : (1 - ((2 : ℝ) ^ s)⁻¹) * endpoint group (scoreWeight score) t a ≤
      target group (scoreWeight score) a) :
    groupCorrection group (scoreWeight score) ((2 : ℝ) ^ s)⁻¹ t a =
      (correctionNumerator group score d t s a : ℝ) / correctionDenominator group score d t := by
  have hdN : 0 < (normalizerNumerator group score d : ℝ) := Nat.cast_pos.mpr (normalizerNumerator_pos group score d)
  have hdE : 0 < (endpointDenominator I d t : ℝ) := by
    apply Nat.cast_pos.mpr
    exact Nat.mul_pos Fintype.card_pos (pow_pos (scale_pos d) _)
  have htwo : 1 ≤ (2 ^ s : ℕ) := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have hdB : 0 < (2 : ℝ) ^ s := by positivity
  have hEp := endpoint_eq_integer_ratio group score d hscore t a
  have hTa := target_eq_integer_ratio group score d (fun g => (hscore g).1) a
  rw [hEp, hTa, Nat.cast_mul] at hdom
  have hm : 0 ≤ ((groupSize group a : ℝ) * weightNumerator score d a / normalizerNumerator group score d -
      (1 - ((2 : ℝ) ^ s)⁻¹) * ((endpointNumerator group score d t a : ℝ) / endpointDenominator I d t)) *
      ((2 : ℝ) ^ s * (normalizerNumerator group score d : ℝ) * endpointDenominator I d t) :=
    mul_nonneg (sub_nonneg.mpr hdom) (by positivity)
  have hs : (2 ^ s - 1) * endpointNumerator group score d t a * normalizerNumerator group score d ≤
      2 ^ s * groupSize group a * weightNumerator score d a * endpointDenominator I d t := by
    have hm' : 0 ≤ (2 : ℝ) ^ s * groupSize group a * weightNumerator score d a * endpointDenominator I d t -
        ((2 : ℝ) ^ s - 1) * endpointNumerator group score d t a * normalizerNumerator group score d := by
      convert hm using 1
      field_simp [hdN.ne', hdE.ne', hdB.ne'] <;> ring
    have hc : (((2 ^ s - 1) * endpointNumerator group score d t a * normalizerNumerator group score d : ℕ) : ℝ) ≤
        ((2 ^ s * groupSize group a * weightNumerator score d a * endpointDenominator I d t : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_sub htwo, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
        sub_nonneg.mp hm'
    exact_mod_cast hc
  unfold groupCorrection correctionLaw correctionNumerator correctionDenominator
  rw [hEp, hTa, Nat.cast_sub hs]
  simp only [Nat.cast_mul, Nat.cast_sub htwo, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  field_simp [hdN.ne', hdE.ne', hdB.ne'] <;> ring

end Dyadic

section Scores

variable {S : Type*} [Fintype S]

/-- Only scores that actually occur become grouped states. -/
abbrev ScoreGroup (score : S → ℤ) := ↥(Finset.univ.image score)

def scoreGroup (score : S → ℤ) (i : S) : ScoreGroup score :=
  ⟨score i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩

theorem scoreGroup_surjective (score : S → ℤ) : Function.Surjective (scoreGroup score) := by
  intro g
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp g.property
  exact ⟨i, Subtype.ext hi⟩

theorem scoreGroup_eq_iff (score : S → ℤ) (i j : S) : scoreGroup score i = scoreGroup score j ↔ score i = score j :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem card_scoreGroup_le (score : S → ℤ) (d : ℕ)
    (h : ∀ i, -(d : ℤ) ≤ score i ∧ score i ≤ (d : ℤ)) : Fintype.card (ScoreGroup score) ≤ 2 * d + 1 := by
  rw [Fintype.card_coe]
  calc
    _ ≤ (Finset.Icc (-(d : ℤ)) (d : ℤ)).card := by
      apply Finset.card_le_card
      intro t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_Icc.mpr (h i)
    _ = _ := by rw [Int.card_Icc]; omega

variable [DecidableEq S] [Nonempty S]

theorem score_group_endpoint_eq_integer_ratio (score : S → ℤ) (d : ℕ)
    (hscore : ∀ i, -(d : ℤ) ≤ score i ∧ score i ≤ (d : ℤ)) (t : ℕ) (g : ScoreGroup score) :
    mass (scoreGroup score) (iterate (transition (fun i => (2 : ℝ) ^ score i)) uniformLaw t) g =
      (endpointNumerator (scoreGroup score) Subtype.val d t g : ℝ) / endpointDenominator S d t := by
  have h (a : ScoreGroup score) : -(d : ℤ) ≤ a.val ∧ a.val ≤ (d : ℤ) := by
    obtain ⟨i, rfl⟩ := scoreGroup_surjective score a
    exact hscore i
  have hm := congrFun (mass_iterate (scoreGroup score) (scoreWeight Subtype.val) t) g
  exact hm.trans (endpoint_eq_integer_ratio (scoreGroup score) Subtype.val d h t g)

theorem score_reconstructedCorrection_eq (score : S → ℤ) (η : ℝ) (t : ℕ) :
    reconstructedCorrection (scoreGroup score) (scoreWeight Subtype.val) η t =
      correctionLaw η (iterate (transition (fun i => (2 : ℝ) ^ score i)) uniformLaw t)
        (weightLaw (fun i => (2 : ℝ) ^ score i)) :=
  reconstructedCorrection_eq (scoreGroup score) (scoreWeight Subtype.val) η t

set_option maxHeartbeats 1200000 in
/-- The grouped implementation computes the same nonnegative correction
law as the paper's token-level mixture at the stated run length. -/
theorem score_grouped_exact_mixture (score : S → ℤ) (d L B : ℕ)
    (hscore : ∀ i, -(d : ℤ) ≤ score i ∧ score i ≤ (d : ℤ))
    (hcard : Fintype.card S ≤ 2 ^ L)
    (hcap : ∀ i, (Fintype.card S : ℝ) * weightLaw (fun j => (2 : ℝ) ^ score j) i ≤ B) :
    let w := fun i => (2 : ℝ) ^ score i
    let t := B * (2 * d + 9 * L)
    let q := iterate (transition w) uniformLaw t
    let η := (2 : ℝ) ^ (-(8 * (L : ℤ)))
    let ν := reconstructedCorrection (scoreGroup score) (scoreWeight Subtype.val) η t
    IsLaw (groupCorrection (scoreGroup score) (scoreWeight Subtype.val) η t) ∧
      IsLaw ν ∧ (fun i => (1 - η) * q i + η * ν i) = weightLaw w := by
  let w := fun i => (2 : ℝ) ^ score i
  let t := B * (2 * d + 9 * L)
  let q := iterate (transition w) uniformLaw t
  let η := (2 : ℝ) ^ (-(8 * (L : ℤ)))
  have hw : ∀ i, 0 < w i := fun _ => zpow_pos (by norm_num) _
  have hη : 0 < η := zpow_pos (by norm_num) _
  have hq : IsLaw q := iterate_isLaw _ _ (transition_rowStochastic w hw) uniformLaw_isLaw t
  have hν := (correctionLaw_isLaw_iff hη q (weightLaw w) hq (weightLaw_isLaw w hw)).mpr
    (dyadic_run_pointwise score d L B hscore hcard hcap)
  have hgroup := mass_isLaw (scoreGroup score) (correctionLaw η q (weightLaw w)) hν
  have hg : mass (scoreGroup score) (correctionLaw η q (weightLaw w)) =
      groupCorrection (scoreGroup score) (scoreWeight Subtype.val) η t :=
    mass_endpoint_correction (scoreGroup score) (scoreWeight Subtype.val) η t
  rw [hg] at hgroup
  exact ⟨hgroup, by rw [score_reconstructedCorrection_eq]; exact hν,
    by rw [score_reconstructedCorrection_eq]; exact correctionLaw_exact hη.ne' q (weightLaw w)⟩

/-- Solve the correction step with natural-number arithmetic on the
observed score groups. -/
theorem score_groupCorrection_eq_integer_ratio (score : S → ℤ) (d L B : ℕ)
    (hscore : ∀ i, -(d : ℤ) ≤ score i ∧ score i ≤ (d : ℤ))
    (hcard : Fintype.card S ≤ 2 ^ L)
    (hcap : ∀ i, (Fintype.card S : ℝ) * weightLaw (fun j => (2 : ℝ) ^ score j) i ≤ B)
    (g : ScoreGroup score) :
    let t := B * (2 * d + 9 * L)
    groupCorrection (scoreGroup score) (scoreWeight Subtype.val) ((2 : ℝ) ^ (-(8 * (L : ℤ)))) t g =
      (correctionNumerator (scoreGroup score) Subtype.val d t (8 * L) g : ℝ) /
        correctionDenominator (scoreGroup score) Subtype.val d t := by
  let t := B * (2 * d + 9 * L)
  let η := (2 : ℝ) ^ (-(8 * (L : ℤ)))
  let group := scoreGroup score
  let weight : ScoreGroup score → ℝ := scoreWeight Subtype.val
  have hη : η = ((2 : ℝ) ^ (8 * L))⁻¹ := by
    unfold η
    rw [zpow_neg, ← zpow_natCast]
    push_cast <;> rfl
  have hηpos : 0 < η := zpow_pos (by norm_num) _
  have h := (score_grouped_exact_mixture score d L B hscore hcard hcap).1.1 g
  change 0 ≤ (target group weight g - (1 - η) * endpoint group weight t g) / η at h
  have hm := mul_nonneg h hηpos.le
  rw [div_mul_cancel₀ _ hηpos.ne'] at hm
  have hdom := sub_nonneg.mp hm
  rw [hη] at hdom
  have hbounded (a : ScoreGroup score) : -(d : ℤ) ≤ a.val ∧ a.val ≤ (d : ℤ) := by
    obtain ⟨i, rfl⟩ := scoreGroup_surjective score a
    exact hscore i
  change groupCorrection group weight η t g = _
  rw [hη]
  exact groupCorrection_eq_integer_ratio group Subtype.val d t (8 * L) hbounded g hdom

end Scores

end MatrixComplexity.SoftmaxSampling.Metropolis.Grouped
