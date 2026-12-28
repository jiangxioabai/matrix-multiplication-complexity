import MatrixComplexityLean.SoftmaxSampler

/-!
# Register widths and work of the integer implementation

The grouped vector is materialized after each step. A product of a wide
integer and a short one uses at most P digit passes on the short side.
A pass scans the wide register once. This counts bit operations even if
several digits fit in a RAM word. All charges are in fixed-size units
that cover one read, one write and a fixed number of Boolean operations.
-/

noncomputable section
namespace MatrixComplexity.SoftmaxSampling

open Metropolis Metropolis.Grouped RationalSampling

def registerBits (d L t : ℕ) := (t + 4) * lengthParameter d L

/-- Units of one wide-by-short product, including its accumulation.
There are m² transitions, a scale product per step, three initial
transition passes, and at most twelve passes per group for the weights,
normalization, differences, cumulative sums and the final searches.
The last two terms charge the two uniform retries. -/
def correctionUnits (m t : ℕ) (draw₁ draw₂ : ℝ) : ℝ :=
  t * ((m:ℝ)^2 + 1) + 3 * (m:ℝ)^2 + 12 * m + 4 + 2 * draw₁ + 2 * draw₂

def registerWork (V d L t m : ℕ) (draw₁ draw₂ : ℝ) : ℝ :=
  8 * (V:ℝ) * lengthParameter d L +
    4 * correctionUnits m t draw₁ draw₂ * registerBits d L t * lengthParameter d L

theorem units_bound (m t : ℕ) {a b : ℝ} (ha : a ≤ 2) (hb : b ≤ 2) :
    correctionUnits m t a b ≤ 16 * ((t:ℝ)+4) * ((m:ℝ)+1)^2 := by
  unfold correctionUnits
  have hm : (0:ℝ) ≤ m := by positivity
  have ht : (0:ℝ) ≤ t := by positivity
  linarith [sq_nonneg (m:ℝ), mul_nonneg ht hm, mul_nonneg ht (sq_nonneg (m:ℝ))]

theorem register_work_le (V d L t m u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    registerWork V d L t m (expectedTrials u) (expectedTrials v) ≤ correctionCharge V d L t m := by
  unfold registerWork correctionCharge registerBits
  dsimp only
  push_cast
  refine le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (units_bound m t (expectedTrials_lt_two hu).le (expectedTrials_lt_two hv).le)
      (by norm_num : (0:ℝ) ≤ 4)) (by positivity)) (by positivity))) ?_
  exact le_of_eq (by ring)

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [DecidableEq I]

/-- A checked implementation of the row recurrence, including enough
space for the residual numerator and each intermediate vector. -/
def Registers (s : I → ℤ) (d L t : ℕ) : Prop :=
  let g := scoreGroup s
  let w := registerBits d L t
  let P := lengthParameter d L
  (∀ a b, transitionNumerator g Subtype.val d a b < 2^P) ∧
  (∀ j ≤ t, shiftAddEndpoint g Subtype.val d L j = endpointNumerator g Subtype.val d j ∧
    ∀ a, shiftAddEndpoint g Subtype.val d L j a < 2^w) ∧
  (∀ a, correctionNumerator g Subtype.val d t (8*L) a < 2^w) ∧
  groupedDigitPasses (ScoreGroup s) d L t ≤ t * Fintype.card (ScoreGroup s)^2 * P

theorem registers_fit (s : I → ℤ) (d L t : ℕ)
    (hs : ∀ i, -(d:ℤ) ≤ s i ∧ s i ≤ (d:ℤ)) (hv : Fintype.card I ≤ 2^L) :
    Registers s d L t := by
  have hs' : ∀ g : ScoreGroup s, -(d:ℤ) ≤ g.val ∧ g.val ≤ (d:ℤ) := by
    intro g
    obtain ⟨i,rfl⟩ := scoreGroup_surjective s g
    exact hs i
  have hp : L + 2*d + 1 ≤ lengthParameter d L := by unfold lengthParameter; omega
  have hw : 8*L + (L+2*d) + (L + t*(L+2*d)) < registerBits d L t := by
    unfold registerBits lengthParameter
    nlinarith
  refine ⟨fun a b => ?_, fun j hj => ?_, fun a => ?_, ?_⟩
  · exact (transitionNumerator_le_pow _ (scoreGroup_surjective s) _ d L hs' hv a b).trans_lt
      (Nat.pow_lt_pow_right (by decide) hp)
  · have he := shiftAddEndpoint_eq _ (scoreGroup_surjective s) _ d L hs' hv j
    refine ⟨he, fun a => ?_⟩
    rw [he]
    apply lt_of_le_of_lt (endpointNumerator_le_pow _ (scoreGroup_surjective s) _ d L hs' hv j a)
    exact Nat.pow_lt_pow_right (by decide) (by
      have := Nat.mul_le_mul_right (L+2*d) hj
      omega)
  · exact (correctionNumerator_le_pow (scoreGroup s) Subtype.val d L t (8*L)
      (fun g => (hs' g).2) hv a).trans_lt (Nat.pow_lt_pow_right (by decide) hw)
  · rw [groupedDigitPasses_eq]
    exact Nat.mul_le_mul_left _ hp

theorem width_le_dimension (V : ℕ) (hV : 2 ≤ V) : width V ≤ dimension V := by
  have h2 : (2:ℝ) ≤ V := by exact_mod_cast hV
  have h0 : 0 < (V:ℝ) := by linarith
  have h1 : (1:ℝ) ≤ Real.logb 2 V := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) h0, Real.rpow_one]
    exact h2
  have hu : Real.logb 2 V ≤ dimension V :=
    le_trans (by nlinarith : Real.logb 2 V ≤ (Real.logb 2 V)^2) (Nat.le_ceil _)
  rw [Real.logb_le_iff_le_rpow (by norm_num) h0, Real.rpow_natCast] at hu
  exact Nat.clog_le_of_le_pow (by exact_mod_cast hu)

/-- A fixed cap removes the polynomial factor even without an entropy promise. -/
theorem constant_cap_sampler (W : Vocabulary I J) (y : Query J)
    (hV : 2 ≤ Fintype.card I) (hd : Fintype.card J = dimension (Fintype.card I))
    (hc : ValidCap W y 8) :
    samplerLaw W y 8 = targetLaw W y ∧
      samplerMeanBound W y 8 ≤ 17 * wordConstant * (Fintype.card J:ℝ)^2 ∧
      samplerMeanBound W y 8 ≤ 17 * wordConstant * (width (Fintype.card I):ℝ)^4 := by
  obtain ⟨h1,h2⟩ := dimension_bounds _ hV
  have hl := width_le_dimension _ hV
  rw [← hd] at h1 h2 hl
  obtain ⟨he,hw⟩ := exact_sampler_and_word_bound W y hV hd hc
  have hu : samplerMeanBound W y 8 ≤ 17 * wordConstant * (Fintype.card J:ℝ)^2 := by
    rw [mul_assoc, mul_left_comm]
    refine hw.trans (mul_le_mul_of_nonneg_left ?_ wordConstant_pos.le)
    have h1' : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast h1
    have hl' : (width (Fintype.card I):ℝ) ≤ Fintype.card J := by exact_mod_cast hl
    push_cast
    nlinarith
  refine ⟨he,hu,hu.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) wordConstant_pos.le)
  rw [show (4:ℕ)=2*2 by decide, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2) _

end MatrixComplexity.SoftmaxSampling
