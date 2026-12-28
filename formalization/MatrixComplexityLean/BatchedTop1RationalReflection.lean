import MatrixComplexityLean.BatchedTop1LeadingSign
import MatrixComplexityLean.BatchedTop1OrthantParity
import Mathlib.Algebra.Ring.Parity

/-!
# Reflected signs of finite rational comparisons

The product of the numerator and denominator reflection phases is one on
the kernel of the difference of their exponent vectors modulo two. This
preserves comparison signs on a common positive-side tail. Fraction
denominators are nonzero there, and any divisor represented by a nonzero
numerator is also nonzero there.
-/

noncomputable section

namespace MatrixComplexity.BatchedTop1

open Filter Set SignType MatrixProductVerification
open scoped BigOperators Topology

variable {L : Type*} [Fintype L]

/-- The real sign attached to a parity flip. -/
def realReflectionPhase (flip : L → ZMod 2) (j : L) : ℝ := (-1) ^ (flip j).val

theorem realReflectionPhase_ne_zero (flip : L → ZMod 2) (j : L) : realReflectionPhase flip j ≠ 0 :=
  pow_ne_zero _ (by simp)

theorem realReflectionPhase_eq_ite (flip : L → ZMod 2) (j : L) :
    realReflectionPhase flip j = if flip j = 0 then 1 else -1 := by
  by_cases h : flip j = 0
  · simp [realReflectionPhase, h]
  · have hv : (flip j).val ≠ 0 := by
      intro he
      exact h (by rw [← ZMod.natCast_zmod_val (flip j), he, Nat.cast_zero])
    have hb := ZMod.val_lt (flip j)
    have hval : (flip j).val = 1 := by omega
    simp [realReflectionPhase, h, hval]

def reflectedPowerSlack (weight : L → ℕ) (flip : L → ZMod 2) (t : ℝ) : L → ℝ :=
  powerSlackCurve weight (realReflectionPhase flip) t

theorem reflectedClaim_eq_add_reflectedPowerSlack (corner : L → ℝ) (weight : L → ℕ)
    (flip : L → ZMod 2) (t : ℝ) :
    reflectedClaim corner (fun j => t ^ weight j) flip = corner + reflectedPowerSlack weight flip t := by
  funext j
  simp only [reflectedClaim, Pi.add_apply, reflectedPowerSlack, powerSlackCurve, realReflectionPhase_eq_ite]
  split_ifs <;> simp

private def reflectionExponent (β : L →₀ ℕ) (flip : L → ZMod 2) : ℕ := ∑ j, (flip j).val * β j

private theorem monomialPhase_reflection (β : L →₀ ℕ) (flip : L → ZMod 2) :
    monomialPhase (realReflectionPhase flip) β = (-1 : ℝ) ^ reflectionExponent β flip := by
  simp only [monomialPhase, realReflectionPhase, ← pow_mul, reflectionExponent]
  exact Finset.prod_pow_eq_pow_sum _ _ _

private theorem reflectionExponent_cast (β : L →₀ ℕ) (flip : L → ZMod 2) :
    (reflectionExponent β flip : ZMod 2) = ∑ j, (β j : ZMod 2) * flip j := by
  simp only [reflectionExponent, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm]

@[simp] theorem monomialPhase_zero_flip (β : L →₀ ℕ) : monomialPhase (realReflectionPhase 0) β = 1 := by
  simp [monomialPhase, realReflectionPhase]

theorem reflected_monomialPhases_mul_eq_one (β γ : L →₀ ℕ) (flip : L → ZMod 2)
    (hk : (∑ j, ((β j : ZMod 2) - (γ j : ZMod 2)) * flip j) = 0) :
    monomialPhase (realReflectionPhase flip) β * monomialPhase (realReflectionPhase flip) γ = 1 := by
  have heq : (∑ j, (β j : ZMod 2) * flip j) = ∑ j, (γ j : ZMod 2) * flip j :=
    sub_eq_zero.mp (by simpa only [sub_mul, Finset.sum_sub_distrib] using hk)
  have hcast : ((reflectionExponent β flip + reflectionExponent γ flip : ℕ) : ZMod 2) = 0 := by
    rw [Nat.cast_add, reflectionExponent_cast, reflectionExponent_cast, heq, ← two_mul]
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  have heven := ZMod.natCast_eq_zero_iff_even.mp hcast
  rw [monomialPhase_reflection, monomialPhase_reflection, ← pow_add, heven.neg_one_pow]

private theorem sign_real_inv (a : ℝ) : sign a⁻¹ = sign a := by
  rcases lt_trichotomy a 0 with hn | rfl | hp
  · rw [sign_neg (inv_lt_zero.mpr hn), sign_neg hn]
  · rw [inv_zero]
  · rw [sign_pos (inv_pos.mpr hp), sign_pos hp]

private theorem sign_real_div (a b : ℝ) : sign (a / b) = sign a * sign b := by
  rw [div_eq_mul_inv, sign_mul, sign_real_inv]

theorem eventually_sign_reflectedPowerSlack (p : MvPolynomial L ℝ) (weight : L → ℕ)
    (β : L →₀ ℕ) (hβ : IsLeadingSlackMonomial p weight β) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ flip : L → ZMod 2,
      sign (MvPolynomial.eval (reflectedPowerSlack weight flip t) p) =
        sign (p.coeff β * monomialPhase (realReflectionPhase flip) β) :=
  eventually_all.mpr fun flip =>
    eventually_sign_powerSlackCurve p weight _ (realReflectionPhase_ne_zero flip) β hβ

private theorem eval_ne_zero_of_reflected_sign (p : MvPolynomial L ℝ) (weight : L → ℕ)
    (β : L →₀ ℕ) (hβ : IsLeadingSlackMonomial p weight β) (flip : L → ZMod 2) (t : ℝ)
    (hs : sign (MvPolynomial.eval (reflectedPowerSlack weight flip t) p) =
      sign (p.coeff β * monomialPhase (realReflectionPhase flip) β)) :
    MvPolynomial.eval (reflectedPowerSlack weight flip t) p ≠ 0 := by
  intro he
  apply mul_ne_zero (MvPolynomial.mem_support_iff.mp hβ.1)
    (monomialPhase_ne_zero _ β (realReflectionPhase_ne_zero flip))
  exact sign_eq_zero_iff.mp (by rw [← hs, he, sign_zero])

theorem eventually_eval_reflectedPowerSlack_ne_zero (p : MvPolynomial L ℝ) (weight : L → ℕ)
    (β : L →₀ ℕ) (hβ : IsLeadingSlackMonomial p weight β) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ flip : L → ZMod 2,
      MvPolynomial.eval (reflectedPowerSlack weight flip t) p ≠ 0 :=
  (eventually_sign_reflectedPowerSlack p weight β hβ).mono fun t hs flip =>
    eval_ne_zero_of_reflected_sign p weight β hβ flip t (hs flip)

def reflectedFractionValue (p q : MvPolynomial L ℝ) (weight : L → ℕ) (flip : L → ZMod 2) (t : ℝ) : ℝ :=
  MvPolynomial.eval (reflectedPowerSlack weight flip t) p /
    MvPolynomial.eval (reflectedPowerSlack weight flip t) q

/-- A reflection in the kernel of the difference of the leading exponent
vectors preserves the sign of a fraction of two nonzero polynomials. -/
theorem eventually_rationalReflection_of_leading (p q : MvPolynomial L ℝ) (weight : L → ℕ)
    (β γ : L →₀ ℕ) (hβ : IsLeadingSlackMonomial p weight β) (hγ : IsLeadingSlackMonomial q weight γ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ flip : L → ZMod 2,
      MvPolynomial.eval (reflectedPowerSlack weight flip t) q ≠ 0 ∧
      reflectedFractionValue p q weight flip t ≠ 0 ∧
      ((∑ j, ((β j : ZMod 2) - (γ j : ZMod 2)) * flip j) = 0 →
        sign (reflectedFractionValue p q weight flip t) = sign (reflectedFractionValue p q weight 0 t)) := by
  filter_upwards [eventually_sign_reflectedPowerSlack p weight β hβ,
    eventually_sign_reflectedPowerSlack q weight γ hγ] with t hp hq
  intro flip
  have hp' := eval_ne_zero_of_reflected_sign p weight β hβ flip t (hp flip)
  have hq' := eval_ne_zero_of_reflected_sign q weight γ hγ flip t (hq flip)
  refine ⟨hq', div_ne_zero hp' hq', fun hk => ?_⟩
  simp only [reflectedFractionValue, sign_real_div, hp flip, hq flip, hp 0, hq 0,
    monomialPhase_zero_flip, mul_one]
  calc
    sign (p.coeff β * monomialPhase (realReflectionPhase flip) β) *
        sign (q.coeff γ * monomialPhase (realReflectionPhase flip) γ) =
      (sign (p.coeff β) * sign (q.coeff γ)) *
        sign (monomialPhase (realReflectionPhase flip) β * monomialPhase (realReflectionPhase flip) γ) := by
      simp only [sign_mul]
      exact mul_mul_mul_comm _ _ _ _
    _ = sign (p.coeff β) * sign (q.coeff γ) := by
      rw [reflected_monomialPhases_mul_eq_one β γ flip hk, sign_one, mul_one]

/-- A finite family of test and divisor fractions has common positive
weights and a single right neighborhood where all denominators are
nonzero. Each nonzero numerator gives a nonzero evaluated fraction, and
each test retains its sign on the kernel of its parity row. -/
theorem exists_finite_rationalLeadingReflections {C : Type*} [Fintype C]
    (numerator denominator : C → MvPolynomial L ℝ) (hden : ∀ i, denominator i ≠ 0) :
    ∃ (weight : L → ℕ) (row : C → L → ZMod 2) (leadN leadD : C → L →₀ ℕ),
      (∀ j, 0 < weight j) ∧
      (∀ i, numerator i ≠ 0 → IsLeadingSlackMonomial (numerator i) weight (leadN i)) ∧
      (∀ i, IsLeadingSlackMonomial (denominator i) weight (leadD i)) ∧
      (∀ i, numerator i = 0 → row i = 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (i : C) (flip : L → ZMod 2),
        MvPolynomial.eval (reflectedPowerSlack weight flip t) (denominator i) ≠ 0 ∧
        (reflectedFractionValue (numerator i) (denominator i) weight flip t ≠ 0 ↔ numerator i ≠ 0) ∧
        ((∑ j, row i j * flip j) = 0 →
          sign (reflectedFractionValue (numerator i) (denominator i) weight flip t) =
            sign (reflectedFractionValue (numerator i) (denominator i) weight 0 t)) ∧
        sign (reflectedFractionValue (numerator i) (denominator i) weight 0 t) =
          sign ((numerator i).coeff (leadN i)) * sign ((denominator i).coeff (leadD i)) := by
  classical
  let polynomials : C ⊕ C → MvPolynomial L ℝ := Sum.elim numerator denominator
  obtain ⟨weight, hpos, hsep⟩ := exists_slackWeights_for_polynomial_supports polynomials
  have nd (i : C) : ∃ γ, IsLeadingSlackMonomial (denominator i) weight γ :=
    exists_leadingSlackMonomial (denominator i) (hden i) weight (hsep (.inr i))
  have nn (i : C) (hi : numerator i ≠ 0) : ∃ β, IsLeadingSlackMonomial (numerator i) weight β :=
    exists_leadingSlackMonomial (numerator i) hi weight (hsep (.inl i))
  let leadD (i : C) : L →₀ ℕ := (nd i).choose
  let leadN (i : C) : L →₀ ℕ := if hi : numerator i ≠ 0 then (nn i hi).choose else 0
  let row (i : C) : L → ZMod 2 := if numerator i = 0 then 0 else fun j =>
    (leadN i j : ZMod 2) - (leadD i j : ZMod 2)
  have hleadN (i : C) (hi : numerator i ≠ 0) : IsLeadingSlackMonomial (numerator i) weight (leadN i) := by
    simpa only [leadN, dite_eq_left hi] using (nn i hi).choose_spec
  have hleadD (i : C) : IsLeadingSlackMonomial (denominator i) weight (leadD i) := (nd i).choose_spec
  refine ⟨weight, row, leadN, leadD, hpos, hleadN, hleadD,
    fun i hi => by simp only [row, if_pos hi], eventually_all.mpr fun i => ?_⟩
  by_cases hi : numerator i = 0
  · exact (eventually_eval_reflectedPowerSlack_ne_zero (denominator i) weight (leadD i) (hleadD i)).mono
      fun _ ht flip => ⟨ht flip, by simp [hi, reflectedFractionValue],
        fun _ => by simp [hi, reflectedFractionValue], by simp [hi, reflectedFractionValue]⟩
  · filter_upwards [eventually_rationalReflection_of_leading (numerator i) (denominator i) weight
        (leadN i) (leadD i) (hleadN i hi) (hleadD i),
      eventually_sign_reflectedPowerSlack (numerator i) weight (leadN i) (hleadN i hi),
      eventually_sign_reflectedPowerSlack (denominator i) weight (leadD i) (hleadD i)] with t ht hsignN hsignD
    intro flip
    obtain ⟨hd, hnonzero, hs⟩ := ht flip
    refine ⟨hd, ⟨fun _ => hi, fun _ => hnonzero⟩, ?_, ?_⟩
    · simpa only [row, if_neg hi] using hs
    · simp only [reflectedFractionValue, sign_real_div, hsignN 0, hsignD 0, monomialPhase_zero_flip, mul_one]

/-- The sign and regularity certificate with its leading terms omitted. -/
theorem exists_finite_rationalReflections {C : Type*} [Fintype C]
    (numerator denominator : C → MvPolynomial L ℝ) (hden : ∀ i, denominator i ≠ 0) :
    ∃ (weight : L → ℕ) (row : C → L → ZMod 2), (∀ j, 0 < weight j) ∧
      (∀ i, numerator i = 0 → row i = 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (i : C) (flip : L → ZMod 2),
        MvPolynomial.eval (reflectedPowerSlack weight flip t) (denominator i) ≠ 0 ∧
        (reflectedFractionValue (numerator i) (denominator i) weight flip t ≠ 0 ↔ numerator i ≠ 0) ∧
        ((∑ j, row i j * flip j) = 0 →
          sign (reflectedFractionValue (numerator i) (denominator i) weight flip t) =
            sign (reflectedFractionValue (numerator i) (denominator i) weight 0 t)) := by
  obtain ⟨weight, row, _, _, hpos, _, _, hzero, htail⟩ :=
    exists_finite_rationalLeadingReflections numerator denominator hden
  exact ⟨weight, row, hpos, hzero, htail.mono fun t ht i flip =>
    ⟨(ht i flip).1, (ht i flip).2.1, (ht i flip).2.2.1⟩⟩

/-- Equality of real signs preserves each of the actual arithmetic path
comparison outcomes. -/
theorem pathSign_holds_iff_of_sign_eq (testSign : PathSign) {a b : ℝ} (hs : sign a = sign b) :
    testSign.holds a ↔ testSign.holds b := by
  cases testSign with
  | negative => simp only [PathSign.holds, ← sign_eq_neg_one_iff, hs]
  | zero => rw [PathSign.holds, PathSign.holds, ← sign_eq_zero_iff, ← sign_eq_zero_iff (a := b), hs]
  | positive => simp only [PathSign.holds, ← sign_eq_one_iff, hs]

end MatrixComplexity.BatchedTop1
