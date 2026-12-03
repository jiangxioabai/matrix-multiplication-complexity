import MatrixComplexityLean.VerificationReverseCompiler
import MatrixComplexityLean.VerificationGateRegularity

/-!
# The derivative computed by the seeded reverse pass

The gate tape is built at the actual forward register values. Reusing the
directional component of the verified two-variable jets identifies the tape
with the real tangent of the program, so residual seeds differentiate the
equality potential at every regular point.
-/

noncomputable section

namespace MatrixComplexity.MatrixProductVerification.ReverseChain

def sumResidualSquares {n : ℕ} (values : ℝ → Fin n → ℝ)
    (tests : List (Fin n × Fin n)) (t : ℝ) : ℝ :=
  (tests.map fun e => (values t e.1 - values t e.2) ^ 2).sum

private theorem hasDerivAt_sumResidualSquares {n : ℕ}
    {values : ℝ → Fin n → ℝ} {t : ℝ} {d : Fin n → ℝ}
    (h : ∀ i, HasDerivAt (fun s => values s i) (d i) t)
    (tests : List (Fin n × Fin n)) :
    HasDerivAt (sumResidualSquares values tests) (2 * residualDerivative (values t) d tests) t := by
  induction tests with
  | nil =>
    change HasDerivAt (fun _ : ℝ => 0) (2 * 0) t
    simpa only [mul_zero] using hasDerivAt_const t (0 : ℝ)
  | cons e tests ih =>
    let f : ℝ → ℝ := fun s => values s e.1 - values s e.2
    have hd : HasDerivAt f (d e.1 - d e.2) t := (h e.1).sub (h e.2)
    have hs := (hd.mul hd).add ih
    change HasDerivAt (fun s => f s ^ 2 + sumResidualSquares values tests s)
      (2 * ((values t e.1 - values t e.2) * (d e.1 - d e.2) +
        residualDerivative (values t) d tests)) t
    rw [show 2 * ((values t e.1 - values t e.2) * (d e.1 - d e.2) +
          residualDerivative (values t) d tests) =
        (d e.1 - d e.2) * f t + f t * (d e.1 - d e.2) +
          2 * residualDerivative (values t) d tests by dsimp [f]; ring]
    rw [show (fun s => f s ^ 2 + sumResidualSquares values tests s) =
        f * f + sumResidualSquares values tests by
      funext s
      simp only [pow_two, Pi.mul_apply, Pi.add_apply]]
    exact hs

/-- Directional differentiation of the half-squared residual potential gives
the pairing computed by the seeded reverse pass. -/
theorem hasDerivAt_potential_reverse {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (tape : Tape ℝ X n) {values : ℝ → Fin n → ℝ} {t : ℝ} (input : X → ℝ)
    (h : ∀ i, HasDerivAt (fun s => values s i) (tape.tangents input i) t)
    (tests : List (Fin n × Fin n)) :
    HasDerivAt (fun s => sumResidualSquares values tests s / 2)
      (dot (tape.reverse (seed (values t) tests)) input) t := by
  rw [tape.dot_reverse_seed]
  have hd := (hasDerivAt_sumResidualSquares h tests).div_const 2
  rwa [mul_comm (2 : ℝ), mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hd

end MatrixComplexity.MatrixProductVerification.ReverseChain

namespace MatrixComplexity.MatrixProductVerification.AnalyticRank

open ReverseChain
open Filter Set
open scoped ContDiff Topology

variable {X I J : Type*}

private def Gate.differential {n : ℕ} (values : Fin n → ℝ) : Gate X n → Step ℝ X n
  | .constant _ => .constant
  | .input x => .input x
  | .add a b => .binary a b 1 1
  | .sub a b => .binary a b 1 (-1)
  | .unary op a => .unary a (op.first (values a))
  | .binary op a b => .binary a b (op.dx (values a) (values b)) (op.dy (values a) (values b))

/-- The tags on the tape are the derivatives of the executed gates, evaluated
using the saved earlier primal registers. -/
def Program.differentialTape (base : X → ℝ) : {n : ℕ} → Program X n → Tape ℝ X n
  | _, .empty => .empty
  | _, .push prev gate => .push (prev.differentialTape base) (gate.differential (prev.eval base))

private theorem Program.tangent_eq_leftJet {n : ℕ} (P : Program X n)
    (base : X → ℝ) (left : X → I → ℝ) (right : X → J → ℝ) (i : I) (g : Fin n) :
    (P.differentialTape base).tangents (fun x => left x i) g =
      (P.evalJet base left right g).left i := by
  induction P with
  | empty => exact Fin.elim0 g
  | push prev gate ih =>
    refine Fin.cases ?_ ih g
    change (gate.differential (prev.eval base)).tangent (fun x => left x i)
        ((prev.differentialTape base).tangents (fun x => left x i)) =
      (gate.runWith Jet.constant (fun x => Jet.input (base x) (left x) (right x))
        Jet.add Jet.sub Jet.unary Jet.binary (prev.evalJet base left right)).left i
    cases gate <;> simp [Gate.differential, Step.tangent, ih, Gate.runWith,
      Jet.constant, Jet.input, Jet.add, Jet.sub, Jet.unary, Jet.binary, sub_eq_add_neg,
      prev.evalJet_value_eq_eval]

/-- On an affine input line, the tangent tape computes the real derivative of
every register at its base point. -/
theorem Program.hasDerivAt_eval_differentialTape {n : ℕ} (P : Program X n)
    (base direction : X → ℝ) (h : P.HasDerivativeDataAt base) (g : Fin n) :
    HasDerivAt (fun t => P.eval (fun x => base x + t * direction x) g)
      ((P.differentialTape base).tangents direction g) 0 := by
  let left : X → Unit → ℝ := fun x _ => direction x
  let right : X → Unit → ℝ := fun _ _ => 0
  have hrealized := (P.evalJet_realizes base left right () () h g).left
  rw [P.tangent_eq_leftJet base left right () g]
  simpa [left, right] using hrealized

/-- Seed each compared pair with its residual, then propagate its contributions
back through the gates to the actual input coordinates. -/
def Program.equalityGradient [DecidableEq X] {n : ℕ} (P : Program X n)
    (tests : List (Fin n × Fin n)) (base : X → ℝ) : X → ℝ :=
  (P.differentialTape base).reverse (seed (P.eval base) tests)

/-- The reverse gradient represents the derivative of the path potential in
every input direction. In an output direction this is the gradient used by
the verification reduction. -/
theorem Program.hasDerivAt_equalityPotential [Fintype X] [DecidableEq X] {n : ℕ}
    (P : Program X n) (tests : List (Fin n × Fin n))
    (base direction : X → ℝ) (h : P.StandardRegularAt base) :
    HasDerivAt (fun t => P.equalityPotential tests (fun x => base x + t * direction x))
      (dot (P.equalityGradient tests base) direction) 0 := by
  have hd := P.hasDerivativeDataAt_of_standardRegularAt base h
  have hchain := hasDerivAt_potential_reverse (P.differentialTape base) direction
    (P.hasDerivAt_eval_differentialTape base direction hd) tests
  simpa [Program.equalityGradient, Program.equalityPotential, sumResidualSquares] using hchain

theorem Program.contDiffAt_equalityPotential [Fintype X] {n : ℕ} {order : ℕ∞ω}
    (P : Program X n) (tests : List (Fin n × Fin n))
    (base : X → ℝ) (h : P.StandardRegularAt base) :
    ContDiffAt ℝ order (P.equalityPotential tests) base := by
  have hsum : ContDiffAt ℝ order (fun value =>
      (tests.map fun e => (P.eval value e.1 - P.eval value e.2) ^ 2).sum) base := by
    induction tests with
    | nil => exact contDiffAt_const
    | cons e tests ih =>
      have hr := (P.contDiffAt_eval (order := order) base h e.1).sub
        (P.contDiffAt_eval (order := order) base h e.2)
      simpa only [List.map_cons, List.sum_cons, pow_two] using (hr.mul hr).add ih
  exact hsum.div_const 2

/-- The seeded reverse computation gives the actual Fréchet derivative as a
linear functional on the finite input coordinate space. -/
theorem Program.fderiv_equalityPotential_apply [Fintype X] [DecidableEq X] {n : ℕ}
    (P : Program X n) (tests : List (Fin n × Fin n))
    (base direction : X → ℝ) (h : P.StandardRegularAt base) :
    fderiv ℝ (P.equalityPotential tests) base direction =
      dot (P.equalityGradient tests base) direction := by
  have hdiff := (P.contDiffAt_equalityPotential (order := 1) tests base h).differentiableAt_one
  have hline : HasDerivAt (fun t : ℝ => base + t • direction) direction 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const direction).const_add base)
  have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    hdiff.hasFDerivAt hline (by rw [zero_smul, add_zero])
  have hreverse := P.hasDerivAt_equalityPotential tests base direction h
  have hfun : (P.equalityPotential tests ∘ fun t : ℝ => base + t • direction) =
      (fun t : ℝ => P.equalityPotential tests (fun x => base x + t * direction x)) := by
    funext t
    change P.equalityPotential tests (base + t • direction) = _
    congr 1
  rw [hfun] at hcomp
  exact hcomp.unique hreverse

private theorem sourceTape_eq_differentialTape {n : ℕ} (P : ReverseCompiler.Source X n)
    (input : X → ℝ) : P.toTape input = P.toProgram.differentialTape input := by
  induction P with
  | empty => rfl
  | push prev gate ih =>
    simp only [ReverseCompiler.Source.toTape, ReverseCompiler.Source.toProgram, Program.differentialTape]
    rw [ih]
    cases gate <;> rfl

/-- A standard program with a regular input admits an actual scalar program
computing the equality-potential gradient. This program uses at most three
times the nonlinear gates of the forward program and is regular wherever
the forward program is regular. -/
theorem Program.exists_equalityGradient_program [DecidableEq X] {n : ℕ}
    (P : Program X n) (tests : List (Fin n × Fin n))
    (hne : ∃ base, P.StandardRegularAt base) :
    ∃ (m : ℕ) (Q : Program X m) (output : X → Fin m),
      Q.nonlinearCount ≤ 3 * P.nonlinearCount ∧
      (∀ value, P.StandardRegularAt value → Q.StandardRegularAt value) ∧
      ∀ value i, Q.eval value (output i) = P.equalityGradient tests value i := by
  obtain ⟨base, hbase⟩ := hne
  obtain ⟨source, rfl⟩ := ReverseCompiler.exists_source_of_standardRegularAt P base hbase
  let code := source.compileReverse tests
  refine ⟨code.length, code.program, code.port, source.compileReverse_nonlinearCount tests,
    fun value h => source.compileReverse_regularAt tests value h, ?_⟩
  intro value i
  change code.value value i = source.toProgram.equalityGradient tests value i
  simpa only [Program.equalityGradient, sourceTape_eq_differentialTape] using
    source.compileReverse_values tests value i

/-- Any fixed list of coordinates of the path gradient is smooth throughout
the regular domain of the forward program. -/
theorem Program.contDiffAt_equalityGradient_outputs [Fintype X] [DecidableEq X]
    {L : Type*} [Fintype L] {n : ℕ} {order : ℕ∞ω}
    (P : Program X n) (tests : List (Fin n × Fin n)) (coordinates : L → X)
    (base : X → ℝ) (h : P.StandardRegularAt base) :
    ContDiffAt ℝ order (fun value k => P.equalityGradient tests value (coordinates k)) base := by
  obtain ⟨_, Q, output, _, hregular, hvalue⟩ := P.exists_equalityGradient_program tests ⟨base, h⟩
  apply contDiffAt_pi.mpr
  intro k
  simpa only [hvalue] using
    Q.contDiffAt_eval (order := order) base (hregular base h) (output (coordinates k))

/-- Applying the mixed-derivative bound to the compiled gradient gives the
constant `6` multiplying the original nonlinear gate count. The selected
coordinates can be only those of the claimed product. -/
theorem coefficientRankAtMost_equalityGradient_mixedDerivative
    {L : Type*} [DecidableEq X] {n : ℕ} (P : Program X n)
    (tests : List (Fin n × Fin n)) (base : X → ℝ) (left : X → I → ℝ) (right : X → J → ℝ)
    (coordinates : L → X) (h : P.StandardRegularAt base) :
    BilinearAlgorithms.CoefficientRankAtMost (fun e : I × (J × L) =>
      deriv (leftSlope fun s t => P.equalityGradient tests
        (fun x => base x + s * left x e.1 + t * right x e.2.1) (coordinates e.2.2)) 0)
      (6 * P.nonlinearCount) := by
  obtain ⟨_, Q, output, hcount, hregular, hvalue⟩ := P.exists_equalityGradient_program tests ⟨base, h⟩
  have hr := coefficientRankAtMost_mixedDerivative_of_standardRegularAt Q base left right
    (output ∘ coordinates) (hregular base h)
  rcases hr with ⟨ι, terms, a, b, c, hcard, hcoeff⟩
  refine ⟨ι, terms, a, b, c, hcard.trans (by omega), ?_⟩
  intro e
  simpa only [Function.comp_apply, hvalue] using hcoeff e

end MatrixComplexity.MatrixProductVerification.AnalyticRank
