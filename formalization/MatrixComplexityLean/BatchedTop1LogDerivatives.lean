import MatrixComplexityLean.BatchedTop1RationalPaths
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The scaled slack derivative of a rational path test

The operator `X j * pderiv j` multiplies each coefficient by its exponent
in coordinate `j`. Along the positive-power curve, removing the least
power from both the polynomial and its scaled derivative gives the
leading exponent as their quotient limit. The quotient rule turns this
into the difference of exponents of the numerator and denominator.
-/

noncomputable section

namespace MatrixComplexity.BatchedTop1

open ArithmeticCircuitDivision (Fraction)
open Filter Set MatrixProductVerification MatrixProductVerification.AnalyticRank
open scoped BigOperators Topology

variable {L : Type*}

def unsignedPowerSlack (weight : L → ℕ) (t : ℝ) : L → ℝ := fun j => t ^ weight j

theorem reflectedPowerSlack_zero (weight : L → ℕ) (t : ℝ) :
    reflectedPowerSlack weight (0 : L → ZMod 2) t = unsignedPowerSlack weight t := by
  funext j
  simp [reflectedPowerSlack, powerSlackCurve, realReflectionPhase, unsignedPowerSlack]

/-- The polynomial whose evaluation is the partial derivative in slack
coordinate `j` multiplied by that coordinate. -/
def slackEulerPolynomial (p : MvPolynomial L ℝ) (j : L) : MvPolynomial L ℝ :=
  MvPolynomial.X j * MvPolynomial.pderiv j p

private theorem slackEulerPolynomial_eq_sum (p : MvPolynomial L ℝ) (j : L) :
    slackEulerPolynomial p j = ∑ γ ∈ p.support, γ j • MvPolynomial.monomial γ (p.coeff γ) := by
  unfold slackEulerPolynomial
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.X_mul_pderiv_monomial]

theorem eval_slackEulerPolynomial [Fintype L] (p : MvPolynomial L ℝ) (j : L) (s : L → ℝ) :
    MvPolynomial.eval s (slackEulerPolynomial p j) =
      ∑ γ ∈ p.support, (γ j : ℝ) * (p.coeff γ * ∏ i, s i ^ γ i) := by
  rw [slackEulerPolynomial_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [map_nsmul, nsmul_eq_mul, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype γ (fun i a => s i ^ a) (fun i => pow_zero _)]

section Weighted

variable [Fintype L]

private theorem prod_unsignedPowerSlack (weight : L → ℕ) (γ : L →₀ ℕ) (t : ℝ) :
    (∏ i, unsignedPowerSlack weight t i ^ γ i) = t ^ slackWeight weight γ := by
  calc
    (∏ i, unsignedPowerSlack weight t i ^ γ i) = ∏ i, t ^ (γ i * weight i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [unsignedPowerSlack, ← pow_mul, Nat.mul_comm (weight i) (γ i)]
    _ = t ^ slackWeight weight γ := Finset.prod_pow_eq_pow_sum _ _ _

private def slackEulerResidual (p : MvPolynomial L ℝ) (weight : L → ℕ) (β : L →₀ ℕ)
    (j : L) (t : ℝ) : ℝ :=
  ∑ γ ∈ p.support, ((γ j : ℝ) * p.coeff γ) * t ^ (slackWeight weight γ - slackWeight weight β)

private theorem eval_slackEulerPolynomial_factorization (p : MvPolynomial L ℝ)
    (weight : L → ℕ) (β : L →₀ ℕ) (hβ : IsLeadingSlackMonomial p weight β) (j : L) (t : ℝ) :
    MvPolynomial.eval (unsignedPowerSlack weight t) (slackEulerPolynomial p j) =
      t ^ slackWeight weight β * slackEulerResidual p weight β j t := by
  rw [eval_slackEulerPolynomial, slackEulerResidual, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hle : slackWeight weight β ≤ slackWeight weight γ := by
    by_cases h : γ = β
    · simpa only [h] using (le_rfl : slackWeight weight β ≤ slackWeight weight β)
    · exact (hβ.2 γ hγ h).le
  have hpow : t ^ slackWeight weight γ =
      t ^ slackWeight weight β * t ^ (slackWeight weight γ - slackWeight weight β) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [prod_unsignedPowerSlack, hpow]
  ac_rfl

private theorem slackEulerResidual_zero (p : MvPolynomial L ℝ) (weight : L → ℕ) (β : L →₀ ℕ)
    (hβ : IsLeadingSlackMonomial p weight β) (j : L) :
    slackEulerResidual p weight β j 0 = (β j : ℝ) * p.coeff β := by
  classical
  unfold slackEulerResidual
  rw [Finset.sum_eq_single β]
  · simp
  · intro γ hγ hne
    have hpow : slackWeight weight γ - slackWeight weight β ≠ 0 :=
      (Nat.sub_pos_of_lt (hβ.2 γ hγ hne)).ne'
    rw [zero_pow hpow, mul_zero]
  · exact fun h => (h hβ.1).elim

/-- The scaled partial derivative of a polynomial, divided by the
polynomial itself, tends to the corresponding leading exponent. -/
theorem tendsto_slackEuler_quotient (p : MvPolynomial L ℝ) (weight : L → ℕ)
    (β : L →₀ ℕ) (hβ : IsLeadingSlackMonomial p weight β) (j : L) :
    Tendsto (fun t => MvPolynomial.eval (unsignedPowerSlack weight t) (slackEulerPolynomial p j) /
      MvPolynomial.eval (unsignedPowerSlack weight t) p) (𝓝[>] (0 : ℝ)) (𝓝 (β j : ℝ)) := by
  let r := slackEulerResidual p weight β j
  let q := slackLeadingResidual p weight (fun _ => 1) β
  have hfall : Continuous r := by
    unfold r slackEulerResidual
    exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_id.pow _)
  have hgall : Continuous q := continuous_slackLeadingResidual p weight (fun _ => 1) β
  have hr0 : r 0 = (β j : ℝ) * p.coeff β := slackEulerResidual_zero p weight β hβ j
  have hq0 : q 0 = p.coeff β := by
    simpa [q, monomialPhase] using slackLeadingResidual_zero p weight (fun _ => 1) β hβ
  have hcoeff : p.coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ.1
  have hqne : q 0 ≠ 0 := by rwa [hq0]
  have hr : Tendsto r (𝓝[>] (0 : ℝ)) (𝓝 (r 0)) := hfall.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hq : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (q 0)) := hgall.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hratio : Tendsto (fun t => r t / q t) (𝓝[>] (0 : ℝ)) (𝓝 (β j : ℝ)) := by
    simpa only [hr0, hq0, mul_div_cancel_right₀ _ hcoeff] using! hr.div hq hqne
  apply Tendsto.congr' _ hratio
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [hpos] with t ht
  have hpoly : MvPolynomial.eval (unsignedPowerSlack weight t) p = t ^ slackWeight weight β * q t := by
    have hz : unsignedPowerSlack weight t = powerSlackCurve weight (fun _ => 1) t := by
      funext j
      simp [powerSlackCurve, unsignedPowerSlack]
    rw [hz]
    exact
      eval_powerSlackCurve_factorization p weight (fun _ => 1) β hβ t
  have heuler : MvPolynomial.eval (unsignedPowerSlack weight t) (slackEulerPolynomial p j) =
      t ^ slackWeight weight β * r t := eval_slackEulerPolynomial_factorization p weight β hβ j t
  rw [heuler, hpoly, mul_div_mul_left _ _ (pow_ne_zero _ ht.ne')]

end Weighted

section Differentiation

variable [DecidableEq L]

/-- Evaluated formal partial derivatives agree with real derivatives when
one input coordinate varies. -/
theorem hasDerivAt_eval_update (p : MvPolynomial L ℝ) (s : L → ℝ) (j : L) :
    HasDerivAt (fun t => MvPolynomial.eval (Function.update s j t) p)
      (MvPolynomial.eval s (MvPolynomial.pderiv j p)) (s j) := by
  have hX (i : L) : HasDerivAt (fun t => MvPolynomial.eval (Function.update s j t) (MvPolynomial.X i))
      (MvPolynomial.eval s (MvPolynomial.pderiv j (MvPolynomial.X i))) (s j) := by
    by_cases hi : i = j
    · subst i
      simpa only [MvPolynomial.eval_X, MvPolynomial.pderiv_X_self, Function.update_self, map_one] using!
        hasDerivAt_id (s j)
    · simpa only [MvPolynomial.eval_X, MvPolynomial.pderiv_X_of_ne hi, Function.update_of_ne hi, map_zero] using
        hasDerivAt_const (s j) (s i)
  have hbase : Function.update s j (s j) = s := Function.update_eq_self j s
  apply p.induction_on (fun c => ?_) (fun p q hp hq => ?_) fun p i hp => ?_
  · simpa only [MvPolynomial.pderiv_C, MvPolynomial.eval_C, map_zero] using hasDerivAt_const (s j) c
  · simpa only [map_add] using! hp.add hq
  · simpa only [MvPolynomial.pderiv_mul, map_mul, map_add, hbase] using! hp.mul (hX i)

def fractionSlackValue (p q : MvPolynomial L ℝ) (s : L → ℝ) : ℝ :=
  MvPolynomial.eval s p / MvPolynomial.eval s q

def slackLogDerivative (F : (L → ℝ) → ℝ) (j : L) (s : L → ℝ) : ℝ :=
  s j * deriv (fun t => F (Function.update s j t)) (s j) / F s

theorem slackLogDerivative_fraction_eq (p q : MvPolynomial L ℝ) (j : L) (s : L → ℝ)
    (hp : MvPolynomial.eval s p ≠ 0) (hq : MvPolynomial.eval s q ≠ 0) :
    slackLogDerivative (fractionSlackValue p q) j s =
      MvPolynomial.eval s (slackEulerPolynomial p j) / MvPolynomial.eval s p -
        MvPolynomial.eval s (slackEulerPolynomial q j) / MvPolynomial.eval s q := by
  have hbase : Function.update s j (s j) = s := Function.update_eq_self j s
  have hden : MvPolynomial.eval (Function.update s j (s j)) q ≠ 0 := by rwa [hbase]
  have hderiv := ((hasDerivAt_eval_update p s j).fun_div (hasDerivAt_eval_update q s j) hden).deriv
  unfold slackLogDerivative fractionSlackValue slackEulerPolynomial
  rw [hderiv]
  simp only [hbase, map_mul, MvPolynomial.eval_X]
  field_simp [hp, hq] <;> ring

theorem tendsto_slackLogDerivative_fraction [Fintype L] (p q : MvPolynomial L ℝ) (weight : L → ℕ)
    (β γ : L →₀ ℕ) (hβ : IsLeadingSlackMonomial p weight β) (hγ : IsLeadingSlackMonomial q weight γ)
    (j : L) : Tendsto (fun t => slackLogDerivative (fractionSlackValue p q) j (unsignedPowerSlack weight t))
      (𝓝[>] (0 : ℝ)) (𝓝 ((β j : ℝ) - (γ j : ℝ))) := by
  have hlim := (tendsto_slackEuler_quotient p weight β hβ j).sub (tendsto_slackEuler_quotient q weight γ hγ j)
  apply Tendsto.congr' _ hlim
  filter_upwards [eventually_eval_reflectedPowerSlack_ne_zero p weight β hβ,
    eventually_eval_reflectedPowerSlack_ne_zero q weight γ hγ] with t hp hq
  have hp' : MvPolynomial.eval (unsignedPowerSlack weight t) p ≠ 0 := by
    simpa only [reflectedPowerSlack_zero] using hp 0
  have hq' : MvPolynomial.eval (unsignedPowerSlack weight t) q ≠ 0 := by
    simpa only [reflectedPowerSlack_zero] using hq 0
  exact (slackLogDerivative_fraction_eq p q j _ hp' hq').symm

end Differentiation

section PathTests

variable {X I : Type*}

def rationalPathTestValue (chart : X → MvPolynomial L ℝ) (path : ArithmeticPath X)
    (i : Fin path.tests.length) (s : L → ℝ) : ℝ :=
  (path.tests.get i).difference (path.program.eval (polynomialInputValue chart s))

/-- The actual value of a test agrees with its symbolic fraction on a
neighborhood of any regular point. This permits differentiating the actual
test on the slack chart. -/
theorem rationalPathTestValue_eventually_eq_fraction [Fintype X] (chart : X → MvPolynomial L ℝ)
    (path : ArithmeticPath X) (i : Fin path.tests.length) (s : L → ℝ)
    (hr : IsRationalProgram path.program) (hregular : path.program.StandardRegularAt (polynomialInputValue chart s)) :
    rationalPathTestValue chart path i =ᶠ[𝓝 s]
      fractionSlackValue (rationalPathTest chart path i).num (rationalPathTest chart path i).den := by
  have hc : Continuous (polynomialInputValue chart) :=
    continuous_pi fun x => MvPolynomial.continuous_eval (chart x)
  have hopen : IsOpen {u : L → ℝ | path.program.StandardRegularAt (polynomialInputValue chart u)} :=
    path.program.isOpen_standardRegularAt.preimage hc
  filter_upwards [hopen.mem_nhds hregular] with u hu
  have hp := rationalPathTest_represents chart path u hr hu i
  exact ((div_eq_iff (isUnit_iff_ne_zero.mp hp.1)).mpr hp.2.symm).symm

variable [DecidableEq L]

private theorem slackLogDerivative_congr {F G : (L → ℝ) → ℝ} {s : L → ℝ}
    (h : F =ᶠ[𝓝 s] G) (j : L) : slackLogDerivative F j s = slackLogDerivative G j s := by
  let line (t : ℝ) := Function.update s j t
  have hbase : line (s j) = s := Function.update_eq_self j s
  have hc : Continuous line := continuous_const.update j continuous_id
  have ht : Tendsto line (𝓝 (s j)) (𝓝 s) := by
    simpa only [hbase] using (hc.continuousAt (x := s j)).tendsto
  have hlocals : (fun t => F (line t)) =ᶠ[𝓝 (s j)] fun t => G (line t) := ht.eventually h
  have hderiv : deriv (fun t => F (Function.update s j t)) (s j) =
      deriv (fun t => G (Function.update s j t)) (s j) := by
    simpa only [line] using hlocals.deriv_eq
  unfold slackLogDerivative
  rw [hderiv, h.self_of_nhds]

theorem tendsto_slackLogDerivative_rationalPathTest [Fintype L] [Fintype X]
    (chart : X → MvPolynomial L ℝ) (path : ArithmeticPath X) (i : Fin path.tests.length)
    (hr : IsRationalProgram path.program) (weight : L → ℕ) (β γ : L →₀ ℕ)
    (hβ : IsLeadingSlackMonomial (rationalPathTest chart path i).num weight β)
    (hγ : IsLeadingSlackMonomial (rationalPathTest chart path i).den weight γ)
    (hregular : ∀ᶠ t in 𝓝[>] (0 : ℝ), path.program.StandardRegularAt
      (polynomialInputValue chart (unsignedPowerSlack weight t))) (j : L) :
    Tendsto (fun t => slackLogDerivative (rationalPathTestValue chart path i) j (unsignedPowerSlack weight t))
      (𝓝[>] (0 : ℝ)) (𝓝 ((β j : ℝ) - (γ j : ℝ))) := by
  apply Tendsto.congr' _ (tendsto_slackLogDerivative_fraction _ _ weight β γ hβ hγ j)
  exact hregular.mono fun t ht => (slackLogDerivative_congr
    (rationalPathTestValue_eventually_eq_fraction chart path i (unsignedPowerSlack weight t) hr ht) j).symm

/-- A selected family of actual comparisons has scaled logarithmic
Jacobian converging to its matrix of leading exponent differences. -/
theorem tendsto_rationalPathSlackJacobian [Fintype L] [Fintype X]
    (chart : X → MvPolynomial L ℝ) (path : ArithmeticPath X) (select : I → Fin path.tests.length)
    (hr : IsRationalProgram path.program) (weight : L → ℕ) (β γ : I → L →₀ ℕ)
    (hβ : ∀ i, IsLeadingSlackMonomial (rationalPathTest chart path (select i)).num weight (β i))
    (hγ : ∀ i, IsLeadingSlackMonomial (rationalPathTest chart path (select i)).den weight (γ i))
    (hregular : ∀ᶠ t in 𝓝[>] (0 : ℝ), path.program.StandardRegularAt
      (polynomialInputValue chart (unsignedPowerSlack weight t))) :
    Tendsto (fun t : ℝ => (fun i j =>
      slackLogDerivative (rationalPathTestValue chart path (select i)) j (unsignedPowerSlack weight t) : Matrix I L ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (fun i j => (β i j : ℝ) - (γ i j : ℝ))) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  exact tendsto_slackLogDerivative_rationalPathTest chart path (select i) hr weight (β i) (γ i)
    (hβ i) (hγ i) hregular j

end PathTests

/-- Once the selected exponent-difference matrix is nonsingular, the
scaled Jacobian is eventually nonsingular and its inverse converges. -/
theorem eventually_jacobian_det_ne_zero_and_tendsto_inv {J : ℝ → Matrix L L ℝ}
    [Fintype L] [DecidableEq L] {E : Matrix L L ℝ}
    (hJ : Tendsto J (𝓝[>] (0 : ℝ)) (𝓝 E)) (hE : E.det ≠ 0) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), (J t).det ≠ 0) ∧
      Tendsto (fun t => (J t)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 (E⁻¹)) := by
  have hdet : Continuous (fun A : Matrix L L ℝ => A.det) := continuous_id.matrix_det
  have hdetLimit : Tendsto (fun t => (J t).det) (𝓝[>] (0 : ℝ)) (𝓝 E.det) :=
    hdet.continuousAt.tendsto.comp hJ
  have hinv : ContinuousAt (Ring.inverse : ℝ → ℝ) E.det := by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hE
  exact ⟨hdetLimit.eventually (eventually_ne_nhds hE),
    (continuousAt_matrix_inv E hinv).tendsto.comp hJ⟩

end MatrixComplexity.BatchedTop1
