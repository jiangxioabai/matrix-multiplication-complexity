import MatrixComplexityLean.BatchedTop1OperandPathTail
import MatrixComplexityLean.BatchedTop1WeightedRank

/-!
# Rank lower bound from the selected reflected path

The abstract chart requirement used here is the affine claim slice of
Theorem 3.2. It says that compensating the bilinear slack displacement by
`-(a*b) • Q` gives an affine input in the two derivative parameters.
-/

noncomputable section

namespace MatrixComplexity.BatchedTop1.OperandOrthantPathTail

open Filter Set BilinearAlgorithms MatrixProductVerification MatrixProductVerification.AnalyticRank
open scoped BigOperators ContDiff Matrix Topology

variable {X A I J L : Type*} [Fintype X] [Fintype A] [Fintype L] [DecidableEq L]
  {tree : ArithmeticDecisionTree X 0} {chart : X → MvPolynomial (L ⊕ A) ℝ} {U : Set (A → ℝ)}

/-- For an actual reflected path on a chart with affine claim slices, its
nonlinear gate count controls the real coefficient border rank of the
bilinear correction. The hypothesis on the chart is an identity of its
original scalar input coordinates. -/
theorem mem_rankClosure_of_restrictedJets (tail : OperandOrthantPathTail tree chart U)
    (target : I × (J × L) → ℝ) (left : I → A → ℝ) (right : J → A → ℝ)
    (inputLeft : ℝ → X → I → ℝ) (inputRight : ℝ → X → J → ℝ)
    (haffine : ∀ t i j a b,
      polynomialInputValue chart (Sum.elim
        (unsignedPowerSlack tail.weight t - (a * b) • (fun k => target (i,j,k)))
        (tail.base + b • right j + a • left i)) =
      fun x => polynomialInputValue chart (Sum.elim (unsignedPowerSlack tail.weight t) tail.base) x +
        a * inputLeft t x i + b * inputRight t x j)
    {r : ℕ} (hr : ∀ t base, tail.path.program.StandardRegularAt base →
      CoefficientRankAtMost (fun e : I × (J × Fin tail.path.registers) =>
        (tail.path.program.evalJet base (inputLeft t) (inputRight t) e.2.2).mixed e.1 e.2.1) r) :
    target ∈ closure {M | CoefficientRankAtMost M r} := by
  let slack := unsignedPowerSlack tail.weight
  let input (t : ℝ) := polynomialInputValue chart (Sum.elim (slack t) tail.base)
  let normalization (t : ℝ) (k : L) := tail.test k (tail.base, slack t)
  let P (t : ℝ) (e : I × (J × L)) := deriv (leftSlope fun a b => tail.test e.2.2
    (tail.base + b • right e.2.1 + a • left e.1, slack t - (a * b) • (fun k => target (e.1,e.2.1,k))) /
      normalization t e.2.2) 0
  let B (t : ℝ) (e : I × (J × L)) := fixedSlackMixedDerivative
    (normalizeAtOperands (operandSlackPathTestValue chart tail.path (tail.select e.2.2) tail.weight) tail.base)
    (left e.1) (right e.2.1) (tail.base, t)
  let B₀ (e : I × (J × L)) := fixedSlackMixedDerivative (normalizedOperandSlackFraction
    (operandCoefficientPolynomial (rationalPathTest chart tail.path (tail.select e.2.2)).num)
    (operandCoefficientPolynomial (rationalPathTest chart tail.path (tail.select e.2.2)).den)
    tail.weight (tail.leadN e.2.2) (tail.leadD e.2.2) tail.base) (left e.1) (right e.2.1) (tail.base, 0)
  have h_B : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 B₀) := by
    refine tendsto_pi_nhds.mpr fun e => ?_
    have h := tail.tendsto_fixedSlackMixedCoefficients left right
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h e.2.2) e.1) e.2.1
  have h_slack : Tendsto slack (𝓝[>] (0 : ℝ)) (𝓝 (0 : L → ℝ)) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    have hc : ContinuousAt (fun t : ℝ => t ^ tail.weight k) 0 := (continuous_id.pow _).continuousAt
    simpa only [zero_pow (tail.weight_pos k).ne'] using! hc.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨hdet, h_inv⟩ := tail.eventually_jacobian_det_ne_zero_and_tendsto_inv
  refine mem_rankClosure_of_normalized_mixed_relation target _ P B tail.slackJacobian slack B₀
    (tail.exponentMatrix⁻¹) h_B h_inv h_slack ?_
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [hdet, hpos, tail.regular_positive_on_tail, tail.selected_nonzero_on_tail]
    with t htDet htPos htReg htNonzero
  have hslackNe (k : L) : slack t k ≠ 0 := (pow_pos htPos _).ne'
  have hscaleNe (k : L) : normalization t k ≠ 0 := htNonzero k
  have hP : CoefficientRankAtMost (P t) r := by
    have h := coefficientRankAtMost_normalizedTests_of_rank tail.path.program (input t) (inputLeft t) (inputRight t)
      (fun k => tail.path.tests.get (tail.select k)) (normalization t) htReg (hr t _ htReg)
    have heq : P t = fun e : I × (J × L) => deriv (leftSlope fun a b =>
        (tail.path.tests.get (tail.select e.2.2)).difference
          (tail.path.program.eval (fun x => input t x + a * inputLeft t x e.1 + b * inputRight t x e.2.1)) /
            normalization t e.2.2) 0 := by
      funext e
      simp only [P, test, rationalPathTestValue, slack, input]
      simp_rw [haffine t e.1 e.2.1]
    exact heq.symm ▸ h
  refine ⟨htDet, hslackNe, hP, fun i j => ?_⟩
  funext k
  have hsmooth : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) (tail.test k) (tail.base, slack t) :=
    tail.contDiffAt_test k (tail.base, slack t) htReg
  have hsmoothFixed : ContDiffAt ℝ ((1 : ℕ∞ω) + 1)
      (fun x => tail.test k (x, slack t) / normalization t k) tail.base :=
    (hsmooth.comp tail.base (contDiffAt_id.prodMk contDiffAt_const)).div_const _
  have hidentity := mixedSlice_normalized_slackDisplacement (left := left i) (right := right j)
    (correction := fun z => target (i,j,z)) hsmooth (hscaleNe k) hslackNe
  have hfixed := mixedSlice_eq_secondFDeriv_of_contDiffAt (left := left i) (right := right j) hsmoothFixed
  rw [hfixed] at hidentity
  simpa only [P, B, normalization, slackJacobian, Matrix.mulVec_apply_eq_sum, Pi.sub_apply,
    fixedSlackMixedDerivative, normalizeAtOperands, operandSlackPathTestValue, test] using hidentity

theorem mem_rankClosure_of_affineClaimSlices (tail : OperandOrthantPathTail tree chart U)
    (target : I × (J × L) → ℝ) (left : I → A → ℝ) (right : J → A → ℝ)
    (inputLeft : ℝ → X → I → ℝ) (inputRight : ℝ → X → J → ℝ)
    (haffine : ∀ t i j a b,
      polynomialInputValue chart (Sum.elim
        (unsignedPowerSlack tail.weight t - (a * b) • (fun k => target (i,j,k)))
        (tail.base + b • right j + a • left i)) =
      fun x => polynomialInputValue chart (Sum.elim (unsignedPowerSlack tail.weight t) tail.base) x +
        a * inputLeft t x i + b * inputRight t x j) :
    target ∈ closure {M | CoefficientRankAtMost M (2 * tail.path.program.nonlinearCount)} := by
  exact tail.mem_rankClosure_of_restrictedJets target left right inputLeft inputRight haffine
    (fun t base _ => coefficientRankAtMost_mixedJet_twice_nonlinearCount tail.path.program
      base (inputLeft t) (inputRight t) (id : Fin tail.path.registers → Fin tail.path.registers))

end MatrixComplexity.BatchedTop1.OperandOrthantPathTail
