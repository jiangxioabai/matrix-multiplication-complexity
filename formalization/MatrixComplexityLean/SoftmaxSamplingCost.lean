import MatrixComplexityLean.SoftmaxGroupedCorrection
import MatrixComplexityLean.SoftmaxRationalSampling
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite operation bounds for the grouped sampler

The wide grouped endpoint integers are multiplied by short transition
entries. Counting this as a product of their respective widths keeps the
cost of the correction quadratic in the vocabulary size, up to factors
polynomial in the score and logarithmic-length parameters.
-/

namespace MatrixComplexity.SoftmaxSampling.Metropolis.Grouped

open scoped BigOperators

section Widths

variable {I G : Type*} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype G] [DecidableEq G]

theorem integerRowSum (group : I → G) (hsurj : Function.Surjective group)
    (score : G → ℤ) (d : ℕ)
    (hscore : ∀ g, -(d : ℤ) ≤ score g ∧ score g ≤ (d : ℤ)) (a : G) :
    ∑ b, transitionNumerator group score d a b = transitionScale I d := by
  have hrow := (groupedTransition_rowStochastic group hsurj (scoreWeight score)
    (fun _ => zpow_pos (by norm_num) _ ) a).2
  have h : ((∑ b, transitionNumerator group score d a b : ℕ) : ℝ) =
      (transitionScale I d : ℝ) := by
    rw [Nat.cast_sum]
    simp_rw [transitionNumerator_eq group score d hscore]
    rw [← Finset.mul_sum, hrow, mul_one]
  exact_mod_cast h

theorem integerEndpointSum (group : I → G) (hsurj : Function.Surjective group)
    (score : G → ℤ) (d : ℕ)
    (hscore : ∀ g, -(d : ℤ) ≤ score g ∧ score g ≤ (d : ℤ)) (t : ℕ) :
    ∑ b, endpointNumerator group score d t b = endpointDenominator I d t := by
  induction t with
  | zero =>
    simpa [endpointNumerator, endpointDenominator, groupSize] using sum_fibers group (fun _ => (1 : ℕ))
  | succ t ih =>
    simp only [endpointNumerator]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, integerRowSum group hsurj score d hscore]
    rw [← Finset.sum_mul, ih]
    simp only [endpointDenominator, pow_succ, Nat.mul_assoc]

theorem transitionScale_le_pow {L : ℕ} (hV : Fintype.card I ≤ 2 ^ L) (d : ℕ) :
    transitionScale I d ≤ 2 ^ (L + 2 * d) := by
  rw [transitionScale, pow_add]
  exact Nat.mul_le_mul_right _ hV

theorem endpointDenominator_le_pow {L : ℕ} (hV : Fintype.card I ≤ 2 ^ L) (d t : ℕ) :
    endpointDenominator I d t ≤ 2 ^ (L + t * (L + 2 * d)) := by
  calc
    _ ≤ 2 ^ L * (2 ^ (L + 2 * d)) ^ t :=
      Nat.mul_le_mul hV (Nat.pow_le_pow_left (transitionScale_le_pow hV d) _)
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mul_comm (L + 2 * d) t]

theorem transitionNumerator_le_pow (group : I → G) (hsurj : Function.Surjective group)
    (score : G → ℤ) (d L : ℕ)
    (hscore : ∀ g, -(d : ℤ) ≤ score g ∧ score g ≤ (d : ℤ)) (hV : Fintype.card I ≤ 2 ^ L) (a b : G) :
    transitionNumerator group score d a b ≤ 2 ^ (L + 2 * d) := by
  calc
    _ ≤ ∑ g, transitionNumerator group score d a g :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    _ = _ := integerRowSum group hsurj score d hscore a
    _ ≤ _ := transitionScale_le_pow hV d

theorem endpointNumerator_le_pow (group : I → G) (hsurj : Function.Surjective group)
    (score : G → ℤ) (d L : ℕ)
    (hscore : ∀ g, -(d : ℤ) ≤ score g ∧ score g ≤ (d : ℤ)) (hV : Fintype.card I ≤ 2 ^ L) (t : ℕ) (a : G) :
    endpointNumerator group score d t a ≤ 2 ^ (L + t * (L + 2 * d)) := by
  calc
    _ ≤ ∑ b, endpointNumerator group score d t b :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    _ = _ := integerEndpointSum group hsurj score d hscore t
    _ ≤ _ := endpointDenominator_le_pow hV d t

theorem normalizerNumerator_le_pow (group : I → G) (score : G → ℤ) (d L : ℕ)
    (hs : ∀ g, score g ≤ (d : ℤ)) (hV : Fintype.card I ≤ 2 ^ L) :
    normalizerNumerator group score d ≤ 2 ^ (L + 2 * d) := by
  have hn : ∑ a, groupSize group a = Fintype.card I := by
    simpa [groupSize] using sum_fibers group (fun _ => (1 : ℕ))
  calc
    _ ≤ ∑ a, groupSize group a * 2 ^ (2 * d) := by
      apply Finset.sum_le_sum
      intro a _
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by decide)
      have := hs a
      omega
    _ = Fintype.card I * 2 ^ (2 * d) := by rw [← Finset.sum_mul, hn]
    _ ≤ _ := transitionScale_le_pow hV d

theorem correctionNumerator_le_pow (group : I → G) (score : G → ℤ) (d L t s : ℕ)
    (hs : ∀ g, score g ≤ (d : ℤ)) (hV : Fintype.card I ≤ 2 ^ L) (a : G) :
    correctionNumerator group score d t s a ≤ 2 ^ (s + (L + 2 * d) + (L + t * (L + 2 * d))) := by
  have ha : groupSize group a * weightNumerator score d a ≤ normalizerNumerator group score d := by
    unfold normalizerNumerator
    exact Finset.single_le_sum (f := fun g => groupSize group g * weightNumerator score d g)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  calc
    _ ≤ 2 ^ s * groupSize group a * weightNumerator score d a * endpointDenominator I d t :=
      Nat.sub_le _ _
    _ = 2 ^ s * (groupSize group a * weightNumerator score d a) * endpointDenominator I d t := by ring
    _ ≤ 2 ^ s * (normalizerNumerator group score d) * endpointDenominator I d t :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha)
    _ ≤ 2 ^ s * 2 ^ (L + 2 * d) * 2 ^ (L + t * (L + 2 * d)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (normalizerNumerator_le_pow group score d L hs hV))
        (endpointDenominator_le_pow hV d t)
    _ = _ := by simp only [pow_add]

end Widths

section BinaryArithmetic

/-- Schoolbook multiplication, reading the low bits of the second
operand. The recursion makes exactly k digit passes. -/
def shiftAddProduct (x : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | y, k + 1 =>
    (if y % 2 = 0 then 0 else x) + 2 * shiftAddProduct x (y / 2) k

theorem shiftAddProduct_eq (x y k : ℕ) (hy : y < 2 ^ k) : shiftAddProduct x y k = x * y := by
  induction k generalizing y with
  | zero =>
    have h : y = 0 := by simp only [pow_zero] at hy; omega
    simp [shiftAddProduct, h]
  | succ k ih =>
    have hy' : y / 2 < 2 ^ k := by
      rw [pow_succ] at hy
      omega
    have hyq := Nat.mod_add_div y 2
    have hb : y % 2 < 2 := Nat.mod_lt _ (by decide)
    have hd : (if y % 2 = 0 then 0 else x) = x * (y % 2) := by
      by_cases hz : y % 2 = 0
      · simp [hz]
      · have ho : y % 2 = 1 := by omega
        simp [ho]
    rw [shiftAddProduct, ih (y / 2) hy', hd]
    calc
      x * (y % 2) + 2 * (x * (y / 2)) = x * (y % 2 + 2 * (y / 2)) := by ring
      _ = _ := by rw [hyq]

end BinaryArithmetic

section GroupedDigitPasses

variable {I G : Type*} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype G] [DecidableEq G]

/-- The grouped integer recurrence using schoolbook multiplication
with a short second operand at every entry. -/
def shiftAddEndpoint (group : I → G) (score : G → ℤ) (d L : ℕ) : ℕ → G → ℕ
  | 0 => groupSize group
  | t + 1 => fun b =>
    ∑ a, shiftAddProduct (shiftAddEndpoint group score d L t a)
      (transitionNumerator group score d a b) (L + 2 * d + 1)

theorem shiftAddEndpoint_eq (group : I → G) (hsurj : Function.Surjective group)
    (score : G → ℤ) (d L : ℕ)
    (hscore : ∀ g, -(d : ℤ) ≤ score g ∧ score g ≤ (d : ℤ))
    (hV : Fintype.card I ≤ 2 ^ L) (t : ℕ) :
    shiftAddEndpoint group score d L t = endpointNumerator group score d t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext b
    simp only [shiftAddEndpoint, endpointNumerator, ih]
    apply Finset.sum_congr rfl
    intro a _
    apply shiftAddProduct_eq
    exact (transitionNumerator_le_pow group hsurj score d L hscore hV a b).trans_lt
      (Nat.pow_lt_pow_right (by decide) (by omega))

/-- Rounds here are individual reads of a digit in the short operand.
The paired shift and addition touch at most the wide register length. -/
def groupedDigitPasses (G : Type*) [Fintype G] (d L t : ℕ) : ℕ :=
  ∑ _ ∈ Finset.range t, ∑ _b : G, ∑ _a : G, (L + 2 * d + 1)

theorem groupedDigitPasses_eq (d L t : ℕ) :
    groupedDigitPasses G d L t = t * (Fintype.card G) ^ 2 * (L + 2 * d + 1) := by
  simp [groupedDigitPasses, Finset.sum_const, nsmul_eq_mul, pow_two, Nat.mul_assoc]

end GroupedDigitPasses

section Cost

def lengthParameter (d L : ℕ) : ℕ := 2 * d + 9 * L + 2
def runLength (B d L : ℕ) : ℕ := B * (2 * d + 9 * L)

/-- Finite bit-operation charge for the correction schedule.

The first term scans and buckets the scores on a word RAM. There are
t grouped matrix-vector products and t denominator-scale products.
The other passes form the scale, normalizer, weights, their partial
sums and sample from the two lists. Charge a length-(t+4)P register
for every large integer, P bits for each short multiplier, and at
most 64(t+4)(m+1)^2 operations of these shapes. This covers two
expected trials for each integer draw.
-/
def correctionCharge (V d L t m : ℕ) : ℕ :=
  let P := lengthParameter d L
  8 * V * P + 64 * (t + 4) ^ 2 * (m + 1) ^ 2 * P ^ 2

/-- Ordinary Metropolis work including its initial token draw and the
branch coin. The fixed charge per step allows one score computation
and the expected costs of the uniform proposal and dyadic test. -/
def ordinaryCharge (B d L : ℕ) : ℕ :=
  16 * (runLength B d L + 1) * lengthParameter d L ^ 2

noncomputable def expectedCharge (V B d L m : ℕ) : ℝ :=
  ordinaryCharge B d L + (2 : ℝ) ^ (-(8 * (L : ℤ))) * correctionCharge V d L (runLength B d L) m

theorem correctionCharge_le (V B d L m : ℕ) (hV : 0 < V) (hB : B ≤ V) (hm : m ≤ 2 * d + 1) :
    correctionCharge V d L (runLength B d L) m ≤ 2048 * V ^ 2 * lengthParameter d L ^ 6 := by
  let P := lengthParameter d L
  have hp : 1 ≤ P := by unfold P lengthParameter; omega
  have hs : 2 * d + 9 * L ≤ P := by unfold P lengthParameter; omega
  have hg : m + 1 ≤ P := by unfold P lengthParameter; omega
  have ht : runLength B d L ≤ V * P := Nat.mul_le_mul hB hs
  have hvp : 1 ≤ V * P := Nat.succ_le_of_lt (Nat.mul_pos hV (by omega))
  have h₁ : runLength B d L + 4 ≤ 5 * V * P := by nlinarith
  have h₂ : V * P ≤ V ^ 2 * P ^ 6 := by
    apply Nat.mul_le_mul
    · simpa using Nat.pow_le_pow_right hV (by decide : 1 ≤ 2)
    · simpa using Nat.pow_le_pow_right (by omega : 0 < P) (by decide : 1 ≤ 6)
  change 8 * V * P + 64 * (runLength B d L + 4) ^ 2 * (m + 1) ^ 2 * P ^ 2 ≤ 2048 * V ^ 2 * P ^ 6
  calc
    _ ≤ 8 * (V ^ 2 * P ^ 6) + 64 * (5 * V * P) ^ 2 * P ^ 2 * P ^ 2 := by
      apply Nat.add_le_add
      · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 8 h₂
      · exact Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left h₁ 2)) (Nat.pow_le_pow_left hg 2))
    _ = 1608 * (V ^ 2 * P ^ 6) := by ring
    _ ≤ _ := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (V ^ 2 * P ^ 6) (by decide : 1608 ≤ 2048)

theorem ordinaryCharge_le (B d L : ℕ) :
    ordinaryCharge B d L ≤ 16 * (B + 1) * lengthParameter d L ^ 3 := by
  let P := lengthParameter d L
  have hp : 1 ≤ P := by unfold P lengthParameter; omega
  have hs : 2 * d + 9 * L ≤ P := by unfold P lengthParameter; omega
  have ht : runLength B d L + 1 ≤ (B + 1) * P := by
    calc
      _ ≤ B * P + P := Nat.add_le_add (Nat.mul_le_mul_left B hs) hp
      _ = _ := by ring
  calc
    _ ≤ 16 * ((B + 1) * P) * P ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 ht)
    _ = _ := by ring

private theorem correctionDiscount (V L : ℕ) (hV : V ≤ 2 ^ L) :
    (2 : ℝ) ^ (-(8 * (L : ℤ))) * (V : ℝ) ^ 2 ≤ 1 := by
  have hpow : (V : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hV
  calc
    _ ≤ (2 : ℝ) ^ (-(8 * (L : ℤ))) * ((2 : ℝ) ^ L) ^ 2 := by gcongr
    _ = (2 : ℝ) ^ (-(8 * (L : ℤ)) + (2 * (L : ℤ))) := by
      have h : ((2 : ℝ) ^ L) ^ 2 = (2 : ℝ) ^ (2 * (L : ℤ)) := by
        rw [← pow_mul, ← zpow_natCast]
        congr 1
        push_cast <;> ring
      rw [h, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    _ ≤ _ := by
      simpa only [zpow_zero] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by omega : -(8 * (L : ℤ)) + (2 * (L : ℤ)) ≤ 0)

theorem expectedCharge_le (V B d L m : ℕ) (hV : 0 < V) (hVL : V ≤ 2 ^ L) (hB : B ≤ V)
    (hm : m ≤ 2 * d + 1) :
    expectedCharge V B d L m ≤ (2064 : ℝ) * ((B : ℝ) + 1) * (lengthParameter d L : ℝ) ^ 6 := by
  let P : ℝ := lengthParameter d L
  let η := (2 : ℝ) ^ (-(8 * (L : ℤ)))
  have hp : 1 ≤ P := by
    have h : 1 ≤ lengthParameter d L := by unfold lengthParameter; omega
    unfold P
    exact_mod_cast h
  have ho : (ordinaryCharge B d L : ℝ) ≤ 16 * ((B : ℝ) + 1) * P ^ 3 := by
    unfold P
    exact_mod_cast (ordinaryCharge_le B d L)
  have hc : (correctionCharge V d L (runLength B d L) m : ℝ) ≤ 2048 * (V : ℝ) ^ 2 * P ^ 6 := by
    unfold P
    exact_mod_cast (correctionCharge_le V B d L m hV hB hm)
  have hη : 0 ≤ η := zpow_nonneg (by norm_num) _
  have hRare : η * correctionCharge V d L (runLength B d L) m ≤ 2048 * P ^ 6 := by
    calc
      _ ≤ η * (2048 * (V : ℝ) ^ 2 * P ^ 6) := mul_le_mul_of_nonneg_left hc hη
      _ = (η * (V : ℝ) ^ 2) * (2048 * P ^ 6) := by ring
      _ ≤ 1 * (2048 * P ^ 6) := mul_le_mul_of_nonneg_right (correctionDiscount V L hVL) (by positivity)
      _ = _ := one_mul _
  have hP : P ^ 3 ≤ P ^ 6 := pow_le_pow_right₀ hp (by decide)
  have hB1 : (1 : ℝ) ≤ (B : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  calc
    _ ≤ 16 * ((B : ℝ) + 1) * P ^ 3 + 2048 * P ^ 6 := add_le_add ho hRare
    _ ≤ 16 * ((B : ℝ) + 1) * P ^ 6 + 2048 * ((B : ℝ) + 1) * P ^ 6 :=
      add_le_add (mul_le_mul_of_nonneg_left hP (by positivity))
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hB1) (by positivity))
    _ = _ := by ring

/-- The quantitative exponent from the cap, including the scan and
multiword correction charge in the low-probability branch. -/
theorem expectedCharge_exponent (V B d L m : ℕ) (α : ℝ) (hV : 0 < V) (hVL : V ≤ 2 ^ L)
    (hB : B ≤ V) (hm : m ≤ 2 * d + 1) (hα : α ≤ 1) (hd : d ≤ L ^ 2)
    (hcap : (B : ℝ) ≤ (V : ℝ) ^ (1 - α) + 1) :
    expectedCharge V B d L m ≤
      (6192 * 13 ^ (6 : ℕ) : ℝ) * (V : ℝ) ^ (1 - α) * ((L : ℝ) + 1) ^ (12 : ℕ) := by
  have hlen : lengthParameter d L ≤ 13 * (L + 1) ^ 2 := by
    unfold lengthParameter
    nlinarith
  have hp : (lengthParameter d L : ℝ) ≤ 13 * ((L : ℝ) + 1) ^ 2 := by exact_mod_cast hlen
  have hv : (1 : ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
  have hX : 1 ≤ (V : ℝ) ^ (1 - α) := Real.one_le_rpow hv (sub_nonneg.mpr hα)
  have hB' : (B : ℝ) + 1 ≤ 3 * (V : ℝ) ^ (1 - α) := by linarith
  calc
    _ ≤ 2064 * ((B : ℝ) + 1) * (lengthParameter d L : ℝ) ^ 6 :=
      expectedCharge_le V B d L m hV hVL hB hm
    _ ≤ 2064 * (3 * (V : ℝ) ^ (1 - α)) * (13 * ((L : ℝ) + 1) ^ 2) ^ 6 := by gcongr
    _ = _ := by ring

end Cost

section GroupSampler

variable {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]

/-- Enumerate the observed groups once and build the weights for the
integer cumulative-interval sampler. -/
def correctionWeights (score : I → ℤ) (d L B m : ℕ) (e : Fin m ≃ ScoreGroup score) : Fin m → ℕ :=
  fun j => correctionNumerator (scoreGroup score) Subtype.val d (runLength B d L) (8 * L) (e j)

theorem correctionWeights_sum (score : I → ℤ) (d L B m : ℕ) (e : Fin m ≃ ScoreGroup score)
    (hscore : ∀ i, -(d : ℤ) ≤ score i ∧ score i ≤ (d : ℤ))
    (hcard : Fintype.card I ≤ 2 ^ L)
    (hcap : ∀ i, (Fintype.card I : ℝ) * weightLaw (fun j => (2 : ℝ) ^ score j) i ≤ B) :
    0 < ∑ j, correctionWeights score d L B m e j ∧
      ∑ j, correctionWeights score d L B m e j =
        correctionDenominator (scoreGroup score) Subtype.val d (runLength B d L) := by
  let ω := correctionNumerator (scoreGroup score) Subtype.val d (runLength B d L) (8 * L)
  let D := correctionDenominator (scoreGroup score) Subtype.val d (runLength B d L)
  have hsum : (∑ g, (ω g : ℝ)) / D = 1 := by
    rw [Finset.sum_div]
    change (∑ g, (correctionNumerator (scoreGroup score) Subtype.val d
      (B * (2 * d + 9 * L)) (8 * L) g : ℝ) /
      correctionDenominator (scoreGroup score) Subtype.val d (B * (2 * d + 9 * L))) = 1
    simp_rw [← score_groupCorrection_eq_integer_ratio score d L B hscore hcard hcap]
    exact (score_grouped_exact_mixture score d L B hscore hcard hcap).1.2
  have hD : (D : ℝ) ≠ 0 := by
    intro h
    simp [h] at hsum
  have hpos : 0 < D := Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hD)
  have hsum' := (div_eq_iff hD).mp hsum
  rw [one_mul, ← Nat.cast_sum] at hsum'
  have hNat : ∑ g, ω g = D := by exact_mod_cast hsum'
  have htotal : ∑ j, correctionWeights score d L B m e j = D := (e.sum_comp ω).trans hNat
  exact ⟨htotal ▸ hpos, htotal⟩

/-- The sampler selected by the exact integer residual weights returns
the group with its required correction probability. -/
theorem correctionGroupRetry_exact (score : I → ℤ) (d L B m : ℕ) (e : Fin m ≃ ScoreGroup score)
    (hscore : ∀ i, -(d : ℤ) ≤ score i ∧ score i ≤ (d : ℤ))
    (hcard : Fintype.card I ≤ 2 ^ L)
    (hcap : ∀ i, (Fintype.card I : ℝ) * weightLaw (fun j => (2 : ℝ) ^ score j) i ≤ B) (j : Fin m) :
    (∑' k : ℕ, RationalSampling.successAfter (List.ofFn (correctionWeights score d L B m e)) j.val k) =
      groupCorrection (scoreGroup score) (scoreWeight Subtype.val) ((2 : ℝ) ^ (-(8 * (L : ℤ))))
        (runLength B d L) (e j) := by
  obtain ⟨hp, he⟩ := correctionWeights_sum score d L B m e hscore hcard hcap
  rw [RationalSampling.exact_law_ofFn _ hp, ← Nat.cast_sum, he]
  exact (score_groupCorrection_eq_integer_ratio score d L B hscore hcard hcap (e j)).symm

/-- Follow the weighted group draw by a uniform draw from its token
list. The resulting atom is exactly the original correction atom. -/
theorem correctionTokenRetry_exact (score : I → ℤ) (d L B m : ℕ) (e : Fin m ≃ ScoreGroup score)
    (hscore : ∀ i, -(d : ℤ) ≤ score i ∧ score i ≤ (d : ℤ))
    (hcard : Fintype.card I ≤ 2 ^ L)
    (hcap : ∀ i, (Fintype.card I : ℝ) * weightLaw (fun j => (2 : ℝ) ^ score j) i ≤ B) (i : I) :
    (∑' k : ℕ, RationalSampling.successAfter (List.ofFn (correctionWeights score d L B m e))
      (e.symm (scoreGroup score i)).val k) / groupSize (scoreGroup score) (scoreGroup score i) =
      correctionLaw ((2 : ℝ) ^ (-(8 * (L : ℤ))))
        (iterate (transition (fun j => (2 : ℝ) ^ score j)) uniformLaw (runLength B d L))
        (weightLaw (fun j => (2 : ℝ) ^ score j)) i := by
  rw [correctionGroupRetry_exact score d L B m e hscore hcard hcap, Equiv.apply_symm_apply]
  exact congrFun (score_reconstructedCorrection_eq score _ _) i

/-- The usual chain and the actual integer-retry correction satisfy
the paper's exact mixture identity. -/
theorem integerRetry_exact_mixture (score : I → ℤ) (d L B m : ℕ) (e : Fin m ≃ ScoreGroup score)
    (hscore : ∀ i, -(d : ℤ) ≤ score i ∧ score i ≤ (d : ℤ))
    (hcard : Fintype.card I ≤ 2 ^ L)
    (hcap : ∀ i, (Fintype.card I : ℝ) * weightLaw (fun j => (2 : ℝ) ^ score j) i ≤ B) :
    let η := (2 : ℝ) ^ (-(8 * (L : ℤ)))
    let q := iterate (transition (fun j => (2 : ℝ) ^ score j)) uniformLaw (runLength B d L)
    let ν := fun i : I =>
      (∑' k : ℕ, RationalSampling.successAfter (List.ofFn (correctionWeights score d L B m e))
        (e.symm (scoreGroup score i)).val k) / groupSize (scoreGroup score) (scoreGroup score i)
    IsLaw ν ∧ (fun i => (1 - η) * q i + η * ν i) = weightLaw (fun j => (2 : ℝ) ^ score j) := by
  dsimp only
  simp_rw [correctionTokenRetry_exact score d L B m e hscore hcard hcap]
  have hη : 0 < (2 : ℝ) ^ (-(8 * (L : ℤ))) := zpow_pos (by norm_num) _
  refine ⟨?_, correctionLaw_exact hη.ne' _ _⟩
  rw [← score_reconstructedCorrection_eq]
  exact (score_grouped_exact_mixture score d L B hscore hcard hcap).2.1

end GroupSampler

end MatrixComplexity.SoftmaxSampling.Metropolis.Grouped
