import MatrixComplexityLean.BatchedTop1SlackWeights
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Basic.Sign.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Leading monomials along positive-power slack curves

Removing the least common power of the scalar parameter leaves an ordinary
polynomial continuous at zero. Its nonzero value at zero is the leading
coefficient multiplied by the coordinate reflection signs to their exponents.
-/

noncomputable section

namespace MatrixComplexity.BatchedTop1

open Filter Set SignType
open scoped BigOperators Topology

variable {L : Type*} [Fintype L]

def slackWeight (weight : L → ℕ) (β : L →₀ ℕ) : ℕ := ∑ j, β j * weight j

def monomialPhase (phase : L → ℝ) (β : L →₀ ℕ) : ℝ := ∏ j, phase j ^ β j

def powerSlackCurve (weight : L → ℕ) (phase : L → ℝ) (t : ℝ) : L → ℝ :=
  fun j => phase j * t ^ weight j

def IsLeadingSlackMonomial (p : MvPolynomial L ℝ) (weight : L → ℕ) (β : L →₀ ℕ) : Prop :=
  β ∈ p.support ∧ ∀ γ ∈ p.support, γ ≠ β → slackWeight weight β < slackWeight weight γ

theorem exists_leadingSlackMonomial (p : MvPolynomial L ℝ) (hp : p ≠ 0) (weight : L → ℕ)
    (hsep : Set.InjOn (slackWeight weight) (↑p.support : Set (L →₀ ℕ))) :
    ∃ β, IsLeadingSlackMonomial p weight β := by
  obtain ⟨β, hβ, hmin⟩ := Finset.exists_min_image p.support (slackWeight weight)
    (MvPolynomial.support_nonempty.mpr hp)
  exact ⟨β, hβ, fun γ hγ hne => lt_of_le_of_ne (hmin γ hγ) (fun heq => hne (hsep hγ hβ heq.symm))⟩

theorem monomialPhase_ne_zero (phase : L → ℝ) (β : L →₀ ℕ) (h : ∀ j, phase j ≠ 0) :
    monomialPhase phase β ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (h j)

private theorem prod_powerSlackCurve (weight : L → ℕ) (phase : L → ℝ) (β : L →₀ ℕ) (t : ℝ) :
    (∏ j, powerSlackCurve weight phase t j ^ β j) = monomialPhase phase β * t ^ slackWeight weight β := by
  have hpower : (∏ j, (t ^ weight j) ^ β j) = t ^ slackWeight weight β := by
    calc
      (∏ j, (t ^ weight j) ^ β j) = ∏ j, t ^ (β j * weight j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← pow_mul, Nat.mul_comm (weight j) (β j)]
      _ = t ^ slackWeight weight β := Finset.prod_pow_eq_pow_sum _ _ _
  simp only [powerSlackCurve, mul_pow, Finset.prod_mul_distrib, hpower, monomialPhase]

/-- Evaluate after removing the lowest weighted power of the curve parameter. -/
def slackLeadingResidual (p : MvPolynomial L ℝ) (weight : L → ℕ) (phase : L → ℝ)
    (β : L →₀ ℕ) (t : ℝ) : ℝ :=
  ∑ γ ∈ p.support, (p.coeff γ * monomialPhase phase γ) * t ^ (slackWeight weight γ - slackWeight weight β)

theorem eval_powerSlackCurve_factorization (p : MvPolynomial L ℝ) (weight : L → ℕ) (phase : L → ℝ)
    (β : L →₀ ℕ) (hβ : IsLeadingSlackMonomial p weight β) (t : ℝ) :
    MvPolynomial.eval (powerSlackCurve weight phase t) p =
      t ^ slackWeight weight β * slackLeadingResidual p weight phase β t := by
  rw [MvPolynomial.eval_eq', slackLeadingResidual, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hle : slackWeight weight β ≤ slackWeight weight γ := by
    by_cases h : γ = β
    · simpa only [h] using (le_rfl : slackWeight weight β ≤ slackWeight weight β)
    · exact (hβ.2 γ hγ h).le
  rw [prod_powerSlackCurve]
  calc
    p.coeff γ * (monomialPhase phase γ * t ^ slackWeight weight γ) =
        (p.coeff γ * monomialPhase phase γ) * t ^ slackWeight weight γ := (mul_assoc _ _ _).symm
    _ = (p.coeff γ * monomialPhase phase γ) *
        (t ^ slackWeight weight β * t ^ (slackWeight weight γ - slackWeight weight β)) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    _ = t ^ slackWeight weight β *
        ((p.coeff γ * monomialPhase phase γ) * t ^ (slackWeight weight γ - slackWeight weight β)) := by
      ac_rfl

theorem continuous_slackLeadingResidual (p : MvPolynomial L ℝ) (weight : L → ℕ) (phase : L → ℝ)
    (β : L →₀ ℕ) : Continuous (slackLeadingResidual p weight phase β) := by
  unfold slackLeadingResidual
  exact continuous_finsetSum _ fun γ _ => continuous_const.mul (continuous_id.pow _)

theorem slackLeadingResidual_zero (p : MvPolynomial L ℝ) (weight : L → ℕ) (phase : L → ℝ)
    (β : L →₀ ℕ) (hβ : IsLeadingSlackMonomial p weight β) :
    slackLeadingResidual p weight phase β 0 = p.coeff β * monomialPhase phase β := by
  classical
  unfold slackLeadingResidual
  rw [Finset.sum_eq_single β]
  · simp
  · intro γ hγ hne
    have hpow : slackWeight weight γ - slackWeight weight β ≠ 0 :=
      (Nat.sub_pos_of_lt (hβ.2 γ hγ hne)).ne'
    rw [zero_pow hpow, mul_zero]
  · exact fun h => (h hβ.1).elim

private theorem eventually_sign_eq_of_continuousAt {f : ℝ → ℝ} {x : ℝ}
    (hc : ContinuousAt f x) (hne : f x ≠ 0) : ∀ᶠ t in 𝓝 x, sign (f t) = sign (f x) := by
  rcases lt_or_gt_of_ne hne with hn | hp
  · have hn' : ∀ᶠ t in 𝓝 x, f t < 0 := hc.eventually (Iio_mem_nhds hn)
    exact hn'.mono fun _ ht => (sign_neg ht).trans (sign_neg hn).symm
  · have hp' : ∀ᶠ t in 𝓝 x, 0 < f t := hc.eventually (Ioi_mem_nhds hp)
    exact hp'.mono fun _ ht => (sign_pos ht).trans (sign_pos hp).symm

/-- Along a positive slack curve, the signed leading coefficient determines
the exact sign for all sufficiently small positive scalar parameters. -/
theorem eventually_sign_powerSlackCurve (p : MvPolynomial L ℝ) (weight : L → ℕ) (phase : L → ℝ)
    (hphase : ∀ j, phase j ≠ 0) (β : L →₀ ℕ) (hβ : IsLeadingSlackMonomial p weight β) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), sign (MvPolynomial.eval (powerSlackCurve weight phase t) p) =
      sign (p.coeff β * monomialPhase phase β) := by
  have hnonzero : slackLeadingResidual p weight phase β 0 ≠ 0 := by
    rw [slackLeadingResidual_zero p weight phase β hβ]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hβ.1) (monomialPhase_ne_zero phase β hphase)
  have hsign : ∀ᶠ t in 𝓝[>] (0 : ℝ), sign (slackLeadingResidual p weight phase β t) =
      sign (slackLeadingResidual p weight phase β 0) := (eventually_sign_eq_of_continuousAt
        (continuous_slackLeadingResidual p weight phase β).continuousAt hnonzero).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [hsign, hpos] with t ht hs
  rw [eval_powerSlackCurve_factorization p weight phase β hβ, sign_mul,
    sign_pos (pow_pos hs _), one_mul, ht, slackLeadingResidual_zero p weight phase β hβ]

/-- A finite set of nonzero polynomials has one set of positive weights and
one positive-side tail on which all selected signed leading terms control
the signs under any of the finitely many coordinate reflections. -/
theorem exists_commonWeights_eventually_signs {C D : Type*} [Fintype C] [Fintype D]
    (p : C → MvPolynomial L ℝ) (hp : ∀ c, p c ≠ 0) (phase : D → L → ℝ)
    (hphase : ∀ d j, phase d j ≠ 0) :
    ∃ (weight : L → ℕ) (leading : C → L →₀ ℕ), (∀ j, 0 < weight j) ∧
      (∀ c, IsLeadingSlackMonomial (p c) weight (leading c)) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ c d,
        sign (MvPolynomial.eval (powerSlackCurve weight (phase d) t) (p c)) =
          sign ((p c).coeff (leading c) * monomialPhase (phase d) (leading c)) := by
  classical
  obtain ⟨weight, hpos, hsep⟩ := exists_slackWeights_for_polynomial_supports p
  have he (c : C) : ∃ β, IsLeadingSlackMonomial (p c) weight β :=
    exists_leadingSlackMonomial (p c) (hp c) weight (hsep c)
  let leading (c : C) := (he c).choose
  have hlead (c : C) : IsLeadingSlackMonomial (p c) weight (leading c) := (he c).choose_spec
  refine ⟨weight, leading, hpos, hlead, eventually_all.mpr fun c => eventually_all.mpr fun d => ?_⟩
  exact eventually_sign_powerSlackCurve (p c) weight (phase d) (hphase d) (leading c) (hlead c)

end MatrixComplexity.BatchedTop1
