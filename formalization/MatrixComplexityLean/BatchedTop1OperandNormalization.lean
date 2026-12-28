import MatrixComplexityLean.BatchedTop1LogDerivatives
import MatrixComplexityLean.BatchedTop1MixedChainRule
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Fixed-slack normalization of rational path tests

Keep the operand parameters as polynomial coefficients while weighting the
slack monomials. After a generic operand specialization, the two lowest
powers cancel when a rational test is divided by its value at the base
operands. The resulting expression has continuous operand Hessian at
zero tilt and supplies the bounded fixed-slack term in the lower bound.
-/

noncomputable section

namespace MatrixComplexity.BatchedTop1

open Filter Set MatrixProductVerification MatrixProductVerification.AnalyticRank
open scoped BigOperators ContDiff Topology

variable {A L : Type*}

/-- Regard the slack variables as variables and the operands as polynomial coefficients. -/
def operandCoefficientPolynomial (p : MvPolynomial (L ⊕ A) ℝ) : MvPolynomial L (MvPolynomial A ℝ) :=
  MvPolynomial.sumAlgEquiv ℝ L A p

def specializeOperandPolynomial (p : MvPolynomial L (MvPolynomial A ℝ)) (x : A → ℝ) : MvPolynomial L ℝ :=
  MvPolynomial.map (MvPolynomial.eval x) p

theorem eval_specializeOperandPolynomial (p : MvPolynomial (L ⊕ A) ℝ) (x : A → ℝ) (s : L → ℝ) :
    MvPolynomial.eval s (specializeOperandPolynomial (operandCoefficientPolynomial p) x) =
      MvPolynomial.eval (Sum.elim s x) p := by
  unfold specializeOperandPolynomial operandCoefficientPolynomial
  apply p.induction_on (fun c => ?_) (fun p q hp hq => ?_) fun p i hp => ?_
  · simp only [MvPolynomial.sumAlgEquiv_C_inl, MvPolynomial.map_C, MvPolynomial.eval_C]
  · simp only [map_add, hp, hq]
  · rcases i with i | i
    · simp only [map_mul, MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.map_X, MvPolynomial.eval_X,
        Sum.elim_inl, hp]
    · simp only [map_mul, MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.map_C, MvPolynomial.eval_C,
        MvPolynomial.eval_X, Sum.elim_inr, hp]

variable [Fintype L]

def IsOperandSlackLeading (p : MvPolynomial L (MvPolynomial A ℝ)) (weight : L → ℕ) (β : L →₀ ℕ) : Prop :=
  β ∈ p.support ∧ ∀ γ ∈ p.support, γ ≠ β → slackWeight weight β < slackWeight weight γ

theorem leadingSlackMonomial_specialize (p : MvPolynomial L (MvPolynomial A ℝ)) (weight : L → ℕ)
    (β : L →₀ ℕ) (hβ : IsOperandSlackLeading p weight β) (x : A → ℝ)
    (hcoeff : MvPolynomial.eval x (p.coeff β) ≠ 0) :
    IsLeadingSlackMonomial (specializeOperandPolynomial p x) weight β := by
  refine ⟨MvPolynomial.mem_support_iff.mpr ?_, fun γ hγ hne => hβ.2 γ ?_ hne⟩
  · simpa only [specializeOperandPolynomial, MvPolynomial.coeff_map] using hcoeff
  · exact MvPolynomial.support_map_subset (MvPolynomial.eval x) p hγ

private theorem exists_operand_eval_ne_zero_in_open [Fintype A] (p : MvPolynomial A ℝ) (hp : p ≠ 0)
    {U : Set (A → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) : ∃ x ∈ U, MvPolynomial.eval x p ≠ 0 := by
  by_contra hnone
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  have hinfinite (j : A) : (Metric.ball (x j) r : Set ℝ).Infinite := by
    rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite ((sub_lt_self _ hr).trans (lt_add_of_pos_right _ hr))
  apply hp
  refine MvPolynomial.funext_set (fun j => Metric.ball (x j) r) hinfinite ?_
  intro y hy
  have hyU : y ∈ U := hball (by rwa [ball_pi x hr])
  have hzero : MvPolynomial.eval y p = 0 := not_ne_iff.mp (fun h => hnone ⟨y, hyU, h⟩)
  simpa only [map_zero] using hzero

/-- A finite family of nonzero test and divisor polynomials has common slack
weights and a base point in the desired open operand patch where every
selected leading coefficient is nonzero. -/
theorem exists_operandBase_preserving_leading [Fintype A] {C : Type*} [Fintype C]
    (p : C → MvPolynomial L (MvPolynomial A ℝ)) (hnonzero : ∀ i, p i ≠ 0)
    {U : Set (A → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (weight : L → ℕ) (lead : C → L →₀ ℕ) (x : A → ℝ), x ∈ U ∧ (∀ j, 0 < weight j) ∧
      (∀ i, IsOperandSlackLeading (p i) weight (lead i)) ∧
      ∀ i, MvPolynomial.eval x ((p i).coeff (lead i)) ≠ 0 := by
  classical
  let allSupport := Finset.univ.biUnion fun i => (p i).support
  obtain ⟨weight, hpositive, hsep⟩ := exists_separating_slackWeights allSupport
  have he (i : C) : ∃ β, IsOperandSlackLeading (p i) weight β := by
    obtain ⟨β, hβ, hmin⟩ := Finset.exists_min_image (p i).support (slackWeight weight)
      (MvPolynomial.support_nonempty.mpr (hnonzero i))
    refine ⟨β, hβ, fun γ hγ hne => lt_of_le_of_ne (hmin γ hγ) ?_⟩
    intro heq
    have hγall : γ ∈ allSupport := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hγ⟩
    have hβall : β ∈ allSupport := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hβ⟩
    exact hne (hsep hγall hβall heq.symm)
  let lead (i : C) := (he i).choose
  have hlead (i : C) : IsOperandSlackLeading (p i) weight (lead i) := (he i).choose_spec
  let product : MvPolynomial A ℝ := ∏ i, (p i).coeff (lead i)
  have hproduct : product ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    MvPolynomial.mem_support_iff.mp (hlead i).1
  obtain ⟨x, hx, hval⟩ := exists_operand_eval_ne_zero_in_open product hproduct hU hne
  have hprodval : (∏ i, MvPolynomial.eval x ((p i).coeff (lead i))) ≠ 0 := by
    simpa only [product, map_prod] using hval
  exact ⟨weight, lead, x, hx, hpositive, hlead, fun i => Finset.prod_ne_zero_iff.mp hprodval i (Finset.mem_univ i)⟩

private theorem prod_operandPowerSlack (weight : L → ℕ) (γ : L →₀ ℕ) (t : ℝ) :
    (∏ j, unsignedPowerSlack weight t j ^ γ j) = t ^ slackWeight weight γ := by
  calc
    (∏ j, unsignedPowerSlack weight t j ^ γ j) = ∏ j, t ^ (γ j * weight j) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [unsignedPowerSlack, ← pow_mul, Nat.mul_comm (weight j) (γ j)]
    _ = t ^ slackWeight weight γ := Finset.prod_pow_eq_pow_sum _ _ _

def operandSlackResidual (p : MvPolynomial L (MvPolynomial A ℝ)) (weight : L → ℕ)
    (β : L →₀ ℕ) (u : (A → ℝ) × ℝ) : ℝ :=
  ∑ γ ∈ p.support, MvPolynomial.eval u.1 (p.coeff γ) * u.2 ^ (slackWeight weight γ - slackWeight weight β)

theorem eval_operandSlack_factorization (p : MvPolynomial L (MvPolynomial A ℝ)) (weight : L → ℕ)
    (β : L →₀ ℕ) (hβ : IsOperandSlackLeading p weight β) (u : (A → ℝ) × ℝ) :
    MvPolynomial.eval (unsignedPowerSlack weight u.2) (specializeOperandPolynomial p u.1) =
      u.2 ^ slackWeight weight β * operandSlackResidual p weight β u := by
  rw [specializeOperandPolynomial, MvPolynomial.eval_map, MvPolynomial.eval₂_eq',
    operandSlackResidual, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hle : slackWeight weight β ≤ slackWeight weight γ := by
    by_cases h : γ = β
    · simpa only [h] using (le_rfl : slackWeight weight β ≤ slackWeight weight β)
    · exact (hβ.2 γ hγ h).le
  have hpow : u.2 ^ slackWeight weight γ =
      u.2 ^ slackWeight weight β * u.2 ^ (slackWeight weight γ - slackWeight weight β) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [prod_operandPowerSlack, hpow]
  ac_rfl

theorem operandSlackResidual_zero (p : MvPolynomial L (MvPolynomial A ℝ)) (weight : L → ℕ)
    (β : L →₀ ℕ) (hβ : IsOperandSlackLeading p weight β) (x : A → ℝ) :
    operandSlackResidual p weight β (x, 0) = MvPolynomial.eval x (p.coeff β) := by
  classical
  unfold operandSlackResidual
  rw [Finset.sum_eq_single β]
  · simp
  · intro γ hγ hne
    have hpow : slackWeight weight γ - slackWeight weight β ≠ 0 :=
      (Nat.sub_pos_of_lt (hβ.2 γ hγ hne)).ne'
    simp only [zero_pow hpow, mul_zero]
  · exact fun h => (h hβ.1).elim

theorem contDiff_operandSlackResidual [Fintype A] {k : ℕ∞ω}
    (p : MvPolynomial L (MvPolynomial A ℝ)) (weight : L → ℕ) (β : L →₀ ℕ) :
    ContDiff ℝ k (operandSlackResidual p weight β) := by
  unfold operandSlackResidual
  apply ContDiff.sum
  intro γ _
  have hcoef : ContDiff ℝ k (fun u : (A → ℝ) × ℝ => MvPolynomial.eval u.1 (p.coeff γ)) := by
    refine contDiff_iff_contDiffAt.mpr fun u => ?_
    exact ((AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.fst ℝ (A → ℝ) ℝ) (p.coeff γ))
      u (mem_univ _)).contDiffAt
  exact hcoef.mul (contDiff_snd.pow _)

def operandPowerFraction (p q : MvPolynomial L (MvPolynomial A ℝ)) (weight : L → ℕ)
    (u : (A → ℝ) × ℝ) : ℝ :=
  MvPolynomial.eval (unsignedPowerSlack weight u.2) (specializeOperandPolynomial p u.1) /
    MvPolynomial.eval (unsignedPowerSlack weight u.2) (specializeOperandPolynomial q u.1)

def normalizeAtOperands {E : Type*} (F : E × ℝ → ℝ) (base : E) (u : E × ℝ) : ℝ :=
  F u / F (base, u.2)

def normalizedOperandSlackFraction (p q : MvPolynomial L (MvPolynomial A ℝ)) (weight : L → ℕ)
    (β γ : L →₀ ℕ) (base : A → ℝ) (u : (A → ℝ) × ℝ) : ℝ :=
  normalizeAtOperands (fun v => operandSlackResidual p weight β v / operandSlackResidual q weight γ v) base u

private theorem operandPowerFraction_factorization (p q : MvPolynomial L (MvPolynomial A ℝ))
    (weight : L → ℕ) (β γ : L →₀ ℕ)
    (hβ : IsOperandSlackLeading p weight β) (hγ : IsOperandSlackLeading q weight γ) (u : (A → ℝ) × ℝ) :
    operandPowerFraction p q weight u =
      (u.2 ^ slackWeight weight β / u.2 ^ slackWeight weight γ) *
        (operandSlackResidual p weight β u / operandSlackResidual q weight γ u) := by
  unfold operandPowerFraction
  rw [eval_operandSlack_factorization p weight β hβ, eval_operandSlack_factorization q weight γ hγ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

/-- Dividing by the fraction at the base operands cancels the slack powers
on the entire operand space at every nonzero scalar parameter. -/
theorem normalizeAtOperands_operandPowerFraction_eq (p q : MvPolynomial L (MvPolynomial A ℝ))
    (weight : L → ℕ) (β γ : L →₀ ℕ)
    (hβ : IsOperandSlackLeading p weight β) (hγ : IsOperandSlackLeading q weight γ)
    (base : A → ℝ) (u : (A → ℝ) × ℝ) (ht : u.2 ≠ 0) :
    normalizeAtOperands (operandPowerFraction p q weight) base u =
      normalizedOperandSlackFraction p q weight β γ base u := by
  unfold normalizeAtOperands normalizedOperandSlackFraction
  rw [operandPowerFraction_factorization p q weight β γ hβ hγ u,
    operandPowerFraction_factorization p q weight β γ hβ hγ (base, u.2)]
  exact mul_div_mul_left _ _ (div_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ ht))

theorem contDiffAt_normalizedOperandSlackFraction [Fintype A] {k : ℕ∞ω}
    (p q : MvPolynomial L (MvPolynomial A ℝ)) (weight : L → ℕ) (β γ : L →₀ ℕ)
    (hβ : IsOperandSlackLeading p weight β) (hγ : IsOperandSlackLeading q weight γ)
    (base : A → ℝ) (hp : MvPolynomial.eval base (p.coeff β) ≠ 0)
    (hq : MvPolynomial.eval base (q.coeff γ) ≠ 0) :
    ContDiffAt ℝ k (normalizedOperandSlackFraction p q weight β γ base) (base, 0) := by
  let residual (u : (A → ℝ) × ℝ) := operandSlackResidual p weight β u / operandSlackResidual q weight γ u
  have hp0 : operandSlackResidual p weight β (base, 0) ≠ 0 := by
    rwa [operandSlackResidual_zero p weight β hβ]
  have hq0 : operandSlackResidual q weight γ (base, 0) ≠ 0 := by
    rwa [operandSlackResidual_zero q weight γ hγ]
  have hres : ContDiffAt ℝ k residual (base, 0) :=
    (contDiff_operandSlackResidual p weight β).contDiffAt.div
      (contDiff_operandSlackResidual q weight γ).contDiffAt hq0
  have hbase : ContDiffAt ℝ k (fun u : (A → ℝ) × ℝ => residual (base, u.2)) (base, 0) :=
    hres.comp (base, 0) (contDiffAt_const.prodMk contDiffAt_snd)
  exact hres.div hbase (div_ne_zero hp0 hq0)

section MixedDerivatives

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def operandFDeriv (f : E × ℝ → F) (u : E × ℝ) : E →L[ℝ] F :=
  fderiv ℝ (fun x => f (x, u.2)) u.1

private theorem contDiffAt_operandFDeriv {f : E × ℝ → F} {u : E × ℝ} {k : ℕ∞ω}
    (hf : ContDiffAt ℝ (k + 1) f u) : ContDiffAt ℝ k (operandFDeriv f) u := by
  let input (v : (E × ℝ) × E) := (v.2, v.1.2)
  have hi : ContDiff ℝ (k + 1) input := contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)
  have hblock : ContDiffAt ℝ (k + 1) (Function.uncurry fun v x => f (x, v.2)) (u, u.1) :=
    hf.comp (u, u.1) hi.contDiffAt
  exact hblock.fderiv_succ contDiffAt_fst

/-- Take the two derivatives in the operands while keeping the scalar slack
parameter fixed. The outer derivative receives `right` and the inner `left`. -/
def fixedSlackMixedDerivative (f : E × ℝ → ℝ) (left right : E) (u : E × ℝ) : ℝ :=
  (fderiv ℝ (fderiv ℝ (fun x => f (x, u.2))) u.1) right left

theorem continuousAt_fixedSlackMixedDerivative {f : E × ℝ → ℝ} {u : E × ℝ}
    (hf : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) f u) (left right : E) :
    ContinuousAt (fixedSlackMixedDerivative f left right) u := by
  have hfirst : ContDiffAt ℝ 1 (operandFDeriv f) u := contDiffAt_operandFDeriv hf
  have hsecond : ContDiffAt ℝ 0 (operandFDeriv (operandFDeriv f)) u :=
    contDiffAt_operandFDeriv (by simpa only [zero_add] using hfirst)
  exact (hsecond.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const

private theorem fixedSlackMixedDerivative_congr_at {f g : E × ℝ → ℝ} {u : E × ℝ}
    (h : (fun x => f (x, u.2)) =ᶠ[𝓝 u.1] fun x => g (x, u.2)) (left right : E) :
    fixedSlackMixedDerivative f left right u = fixedSlackMixedDerivative g left right u := by
  have hfirst : (fderiv ℝ fun x => f (x, u.2)) =ᶠ[𝓝 u.1] (fderiv ℝ fun x => g (x, u.2)) := h.fderiv
  unfold fixedSlackMixedDerivative
  rw [hfirst.fderiv_eq (𝕜 := ℝ)]

end MixedDerivatives

theorem fixedSlackMixedDerivative_normalizedOperandSlackFraction_zero [Fintype A]
    (p q : MvPolynomial L (MvPolynomial A ℝ)) (weight : L → ℕ) (β γ : L →₀ ℕ)
    (hβ : IsOperandSlackLeading p weight β) (hγ : IsOperandSlackLeading q weight γ)
    (base left right : A → ℝ) :
    fixedSlackMixedDerivative (normalizedOperandSlackFraction p q weight β γ base) left right (base, 0) =
      fixedSlackMixedDerivative (normalizeAtOperands (fun u : (A → ℝ) × ℝ =>
        MvPolynomial.eval u.1 (p.coeff β) / MvPolynomial.eval u.1 (q.coeff γ)) base) left right (base, 0) := by
  apply fixedSlackMixedDerivative_congr_at
  exact Eventually.of_forall fun x => by
    simp only [normalizedOperandSlackFraction, normalizeAtOperands, operandSlackResidual_zero p weight β hβ,
      operandSlackResidual_zero q weight γ hγ]

/-- The normalized fixed-slack mixed derivative of the rational test
extends continuously to zero after cancelling the common slack powers. -/
theorem tendsto_normalized_operandPowerFraction_mixed [Fintype A]
    (p q : MvPolynomial L (MvPolynomial A ℝ)) (weight : L → ℕ) (β γ : L →₀ ℕ)
    (hβ : IsOperandSlackLeading p weight β) (hγ : IsOperandSlackLeading q weight γ)
    (base left right : A → ℝ) (hp : MvPolynomial.eval base (p.coeff β) ≠ 0)
    (hq : MvPolynomial.eval base (q.coeff γ) ≠ 0) :
    Tendsto (fun t => fixedSlackMixedDerivative (normalizeAtOperands (operandPowerFraction p q weight) base)
      left right (base, t)) (𝓝[>] (0 : ℝ))
      (𝓝 (fixedSlackMixedDerivative (normalizedOperandSlackFraction p q weight β γ base) left right (base, 0))) := by
  have hpath : Tendsto (fun t : ℝ => (base, t)) (𝓝[>] (0 : ℝ)) (𝓝 (base, 0)) := by
    have hc : Continuous (fun t : ℝ => (base, t)) := continuous_const.prodMk continuous_id
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hc := continuousAt_fixedSlackMixedDerivative
    (contDiffAt_normalizedOperandSlackFraction p q weight β γ hβ hγ base hp hq) left right
  apply Tendsto.congr' _ (hc.tendsto.comp hpath)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [hpos] with t ht
  refine (fixedSlackMixedDerivative_congr_at ?_ left right).symm
  exact Eventually.of_forall fun x => normalizeAtOperands_operandPowerFraction_eq p q weight β γ
    hβ hγ base (x, t) ht.ne'

def operandSlackPathTestValue {X : Type*} (chart : X → MvPolynomial (L ⊕ A) ℝ)
    (path : ArithmeticPath X) (i : Fin path.tests.length) (weight : L → ℕ) (u : (A → ℝ) × ℝ) : ℝ :=
  rationalPathTestValue chart path i (Sum.elim (unsignedPowerSlack weight u.2) u.1)

/-- At each regular point on the positive tail, the actual test agrees with
its static polynomial fraction on an operand neighborhood. Its normalized
fixed-slack mixed derivative therefore has the same limit. -/
theorem tendsto_normalized_operandSlackPathTest_mixed [Fintype A] {X : Type*} [Fintype X]
    (chart : X → MvPolynomial (L ⊕ A) ℝ) (path : ArithmeticPath X) (i : Fin path.tests.length)
    (weight : L → ℕ) (β γ : L →₀ ℕ) (hr : IsRationalProgram path.program) (base left right : A → ℝ)
    (hβ : IsOperandSlackLeading (operandCoefficientPolynomial (rationalPathTest chart path i).num) weight β)
    (hγ : IsOperandSlackLeading (operandCoefficientPolynomial (rationalPathTest chart path i).den) weight γ)
    (hp : MvPolynomial.eval base ((operandCoefficientPolynomial (rationalPathTest chart path i).num).coeff β) ≠ 0)
    (hq : MvPolynomial.eval base ((operandCoefficientPolynomial (rationalPathTest chart path i).den).coeff γ) ≠ 0)
    (hregular : ∀ᶠ t in 𝓝[>] (0 : ℝ), path.program.StandardRegularAt
      (polynomialInputValue chart (Sum.elim (unsignedPowerSlack weight t) base))) :
    Tendsto (fun t => fixedSlackMixedDerivative
      (normalizeAtOperands (operandSlackPathTestValue chart path i weight) base) left right (base, t))
      (𝓝[>] (0 : ℝ))
      (𝓝 (fixedSlackMixedDerivative (normalizedOperandSlackFraction
        (operandCoefficientPolynomial (rationalPathTest chart path i).num)
        (operandCoefficientPolynomial (rationalPathTest chart path i).den) weight β γ base)
        left right (base, 0))) := by
  let p := operandCoefficientPolynomial (rationalPathTest chart path i).num
  let q := operandCoefficientPolynomial (rationalPathTest chart path i).den
  apply Tendsto.congr' _ (tendsto_normalized_operandPowerFraction_mixed p q weight β γ hβ hγ base left right hp hq)
  filter_upwards [hregular] with t ht
  let join (x : A → ℝ) := Sum.elim (unsignedPowerSlack weight t) x
  have hjoin : Continuous join := by
    apply continuous_pi
    intro j
    rcases j with j | j
    · exact continuous_const
    · exact continuous_apply j
  have hlocals := (hjoin.continuousAt (x := base)).tendsto.eventually
    (rationalPathTestValue_eventually_eq_fraction chart path i (join base) hr ht)
  have hslice : (fun x => operandSlackPathTestValue chart path i weight (x, t)) =ᶠ[𝓝 base]
      fun x => operandPowerFraction p q weight (x, t) := by
    simpa only [Function.comp_def, operandSlackPathTestValue, operandPowerFraction, fractionSlackValue,
      eval_specializeOperandPolynomial, join, p, q] using! hlocals
  have hnorm : (fun x => normalizeAtOperands (operandSlackPathTestValue chart path i weight) base (x, t))
      =ᶠ[𝓝 base] fun x => normalizeAtOperands (operandPowerFraction p q weight) base (x, t) :=
    hslice.mono fun x hx => congrArg₂ (· / ·) hx hslice.self_of_nhds
  exact (fixedSlackMixedDerivative_congr_at hnorm left right).symm

/-- Assemble the limits for the chosen tests and any two families of
operand directions. For coordinate directions this is the full fixed-slack
mixed coefficient array. -/
theorem tendsto_normalized_operandSlackPathTest_coefficients [Fintype A] {X I J K : Type*} [Fintype X]
    (chart : X → MvPolynomial (L ⊕ A) ℝ) (path : ArithmeticPath X) (select : K → Fin path.tests.length)
    (weight : L → ℕ) (β γ : K → L →₀ ℕ) (hr : IsRationalProgram path.program)
    (base : A → ℝ) (left : I → A → ℝ) (right : J → A → ℝ)
    (hβ : ∀ k, IsOperandSlackLeading (operandCoefficientPolynomial (rationalPathTest chart path (select k)).num)
      weight (β k))
    (hγ : ∀ k, IsOperandSlackLeading (operandCoefficientPolynomial (rationalPathTest chart path (select k)).den)
      weight (γ k))
    (hp : ∀ k, MvPolynomial.eval base
      ((operandCoefficientPolynomial (rationalPathTest chart path (select k)).num).coeff (β k)) ≠ 0)
    (hq : ∀ k, MvPolynomial.eval base
      ((operandCoefficientPolynomial (rationalPathTest chart path (select k)).den).coeff (γ k)) ≠ 0)
    (hregular : ∀ᶠ t in 𝓝[>] (0 : ℝ), path.program.StandardRegularAt
      (polynomialInputValue chart (Sum.elim (unsignedPowerSlack weight t) base))) :
    Tendsto (fun t k i j => fixedSlackMixedDerivative
      (normalizeAtOperands (operandSlackPathTestValue chart path (select k) weight) base)
      (left i) (right j) (base, t)) (𝓝[>] (0 : ℝ))
      (𝓝 (fun k i j => fixedSlackMixedDerivative (normalizedOperandSlackFraction
        (operandCoefficientPolynomial (rationalPathTest chart path (select k)).num)
        (operandCoefficientPolynomial (rationalPathTest chart path (select k)).den) weight (β k) (γ k) base)
        (left i) (right j) (base, 0))) := by
  refine tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  exact tendsto_normalized_operandSlackPathTest_mixed chart path (select k) weight (β k) (γ k) hr
    base (left i) (right j) (hβ k) (hγ k) (hp k) (hq k) hregular

section LogarithmicCorrection

variable [DecidableEq L] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normalizedSlackDirection_eq_logDerivative_sum {H : E × (L → ℝ) → ℝ}
    {base : E} {slack : L → ℝ} (correction : L → ℝ)
    (hH : DifferentiableAt ℝ H (base, slack)) (hvalue : H (base, slack) ≠ 0)
    (hslack : ∀ j, slack j ≠ 0) :
    fderiv ℝ (fun w => H w / H (base, slack)) (base, slack) (0, correction) =
      ∑ j, slackLogDerivative (fun s => H (base, s)) j slack * (correction j / slack j) := by
  let D := fderiv ℝ H (base, slack)
  have hnormalize : HasFDerivAt (fun w => H w / H (base, slack)) ((H (base, slack))⁻¹ • D) (base, slack) := by
    simpa only [div_eq_mul_inv, D] using hH.hasFDerivAt.mul_const ((H (base, slack))⁻¹)
  have hdecompose : ((0 : E), correction) = ∑ j, correction j • ((0 : E), Pi.single j (1 : ℝ)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simpa [Prod.snd_sum] using pi_eq_sum_univ' correction
  rw [hnormalize.fderiv]
  change (H (base, slack))⁻¹ * D (0, correction) = _
  rw [hdecompose, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hline : HasDerivAt (fun u : ℝ => (base, Function.update slack j u))
      ((0 : E), Pi.single j (1 : ℝ)) (slack j) :=
    (hasDerivAt_const (slack j) base).prodMk (hasDerivAt_update slack j (slack j))
  have hpartial : deriv (fun u : ℝ => H (base, Function.update slack j u)) (slack j) =
      D (0, Pi.single j (1 : ℝ)) :=
    (hH.hasFDerivAt.comp_hasDerivAt_of_eq (slack j) hline (by simp)).deriv
  rw [map_smul, smul_eq_mul, slackLogDerivative, hpartial]
  field_simp [hvalue, hslack j] <;> ring

/-- Equation (3) at one selected comparison. The fixed slack mixed term
and the correction by the logarithmic Jacobian use the same test and
the same base normalization. -/
theorem mixedSlice_normalized_slackDisplacement {H : E × (L → ℝ) → ℝ}
    {base left right : E} {slack correction : L → ℝ}
    (hH : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) H (base, slack)) (hvalue : H (base, slack) ≠ 0)
    (hslack : ∀ j, slack j ≠ 0) :
    deriv (leftSlope fun u v => H (base + v • right + u • left, slack - (u * v) • correction) /
      H (base, slack)) 0 =
      deriv (leftSlope fun u v => H (base + v • right + u • left, slack) / H (base, slack)) 0 -
        ∑ j, slackLogDerivative (fun s => H (base, s)) j slack * (correction j / slack j) := by
  have hnormalize : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) (fun w => H w / H (base, slack)) (base, slack) :=
    hH.div_const (H (base, slack))
  have h := mixedSlice_slackDisplacement (left := left) (right := right) (correction := correction) hnormalize
  rw [normalizedSlackDirection_eq_logDerivative_sum correction (hH.differentiableAt (by simp)) hvalue hslack] at h
  exact h

end LogarithmicCorrection

end MatrixComplexity.BatchedTop1
