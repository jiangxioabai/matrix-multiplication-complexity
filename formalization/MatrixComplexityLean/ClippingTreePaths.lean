import MatrixComplexityLean.ClippingSquareRootGates
import MatrixComplexityLean.VerificationReverseCompiler
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Regular execution paths of algebraic clipping trees

The source evaluator checks the domains of divisions and square roots. On a
nonempty input ball one execution has fixed comparison signs. Its division
denominators and retained square roots remain regular, and the zero square
roots can be replaced by literal zero registers. The resulting straight-line
program preserves every output coordinate within the original scalar cost.
-/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping

open MatrixProductVerification.AnalyticRank Filter Set
open scoped ContDiff Topology

/-- A source instruction appends one scalar to the register history. -/
inductive ClippingInstruction (X : Type*) (n : ℕ) where
  | constant (value : ℝ)
  | input (index : X)
  | add (left right : Fin n)
  | sub (left right : Fin n)
  | mul (left right : Fin n)
  | div (numerator denominator : Fin n)
  | sqrt (radicand : Fin n)

private def gateCost {X : Type*} {n : ℕ} : Gate X n → ℕ
  | .constant _ | .input _ => 0
  | _ => 1

/-- Scalar arithmetic charges only, with free input and constant loads. -/
def clippingProgramCost {X : Type*} : {n : ℕ} → Program X n → ℕ
  | _, .empty => 0
  | _, .push prev gate => clippingProgramCost prev + gateCost gate

theorem clippingProgramCost_eq_arithmeticCount {X : Type*} {n : ℕ} (P : Program X n) :
    clippingProgramCost P = P.arithmeticCount := by
  induction P with
  | empty => rfl
  | push prev gate ih =>
    have hg : gateCost gate = gate.arithmeticCost := by cases gate <;> rfl
    simp only [clippingProgramCost, Program.arithmeticCount, ih, hg]

namespace ClippingInstruction

variable {X : Type*} {n : ℕ}

def toGate : ClippingInstruction X n → Gate X n
  | .constant value => .constant value
  | .input index => .input index
  | .add left right => .add left right
  | .sub left right => .sub left right
  | .mul left right => .binary Binary.mul left right
  | .div numerator denominator => .binary Binary.div numerator denominator
  | .sqrt radicand => .unary squareRoot radicand

def cost (gate : ClippingInstruction X n) : ℕ := gateCost gate.toGate

def DefinedAt (gate : ClippingInstruction X n) (history : Fin n → ℝ) : Prop :=
  match gate with
  | .div _ denominator => history denominator ≠ 0
  | .sqrt radicand => 0 ≤ history radicand
  | _ => True

def value (gate : ClippingInstruction X n) (input : X → ℝ) (history : Fin n → ℝ) : ℝ :=
  gate.toGate.runWith id input (· + ·) (· - ·) Unary.value Binary.value history

private theorem regular_push {gate : ClippingInstruction X n} {P : Program X n} {x : X → ℝ}
    (hP : clipRegularAt x P) (hdom : gate.DefinedAt (P.eval x))
    (hsqrt : ∀ a, gate = .sqrt a → 0 < P.eval x a) :
    clipRegularAt x (P.push gate.toGate) := by
  refine ⟨hP, ?_⟩
  cases gate with
  | sqrt a => exact ⟨rfl, hsqrt a rfl⟩
  | div a b => exact Or.inr ⟨rfl, hdom⟩
  | mul a b => exact Or.inl rfl
  | constant _ | input _ | add _ _ | sub _ _ => trivial

private theorem exists_regular_push [Fintype X] (gate : ClippingInstruction X n)
    (P : Program X n) {U : Set (X → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hreg : ∀ x ∈ U, clipRegularAt x P) (hdom : ∀ x ∈ U, gate.DefinedAt (P.eval x)) :
    ∃ (V : Set (X → ℝ)) (g : Gate X n), V ⊆ U ∧ IsOpen V ∧ V.Nonempty ∧
      (∀ x ∈ V, clipRegularAt x (P.push g)) ∧
      (∀ x ∈ V, (P.push g).eval x = Fin.cons (gate.value x (P.eval x)) (P.eval x)) ∧
      gateCost g ≤ gate.cost := by
  by_cases h : ∃ a, gate = .sqrt a
  · obtain ⟨a, rfl⟩ := h
    have hcont : ContinuousOn (fun x => P.eval x a) U := fun x hx =>
      (contDiffAt_eval_of_clipRegularAt (order := 1) P x (hreg x hx) a).continuousAt.continuousWithinAt
    obtain ⟨V, hVU, hV, hVne, hcase⟩ := sqrt_open_path hU hne hcont hdom
    rcases hcase with hpos | hzero
    · refine ⟨V, (ClippingInstruction.sqrt a).toGate, hVU, hV, hVne, ?_, fun _ _ => rfl, le_rfl⟩
      intro x hx
      exact ⟨hreg x (hVU hx), rfl, hpos x hx⟩
    · refine ⟨V, .constant 0, hVU, hV, hVne,
        fun x hx => ⟨hreg x (hVU hx), trivial⟩, ?_, by simp [cost, gateCost, toGate]⟩
      intro x hx
      change (Fin.cons (0 : ℝ) (P.eval x) : Fin (n+1) → ℝ) =
        (Fin.cons (Real.sqrt (P.eval x a)) (P.eval x) : Fin (n+1) → ℝ)
      rw [hzero x hx]
  · refine ⟨U, gate.toGate, Subset.rfl, hU, hne, ?_, fun _ _ => rfl, le_rfl⟩
    intro x hx
    exact regular_push (hreg x hx) (hdom x hx) (fun a ha => (h ⟨a, ha⟩).elim)

end ClippingInstruction

inductive ClippingComparison where
  | negative
  | equal
  | positive

private def comparisonSign (d : ℝ) : ClippingComparison :=
  if d < 0 then .negative else if d = 0 then .equal else .positive

private theorem exists_comparison_open_path {B : Type*} [TopologicalSpace B] {U : Set B}
    {f : B → ℝ} (hU : IsOpen U) (hne : U.Nonempty) (hf : ContinuousOn f U) :
    ∃ (V : Set B) (sign : ClippingComparison), V ⊆ U ∧ IsOpen V ∧ V.Nonempty ∧
      ∀ x ∈ V, comparisonSign (f x) = sign := by
  by_cases hzero : ∀ x ∈ U, f x = 0
  · exact ⟨U, .equal, Subset.rfl, hU, hne, fun x hx => by simp [comparisonSign, hzero x hx]⟩
  · have hex : ∃ x ∈ U, f x ≠ 0 := by
      by_contra hn
      exact hzero (fun x hx => by by_contra hh; exact hn ⟨x, hx, hh⟩)
    obtain ⟨x, hx, hfx⟩ := hex
    rcases lt_or_gt_of_ne hfx with hneg | hpos
    · refine ⟨U ∩ f ⁻¹' Iio 0, .negative, inter_subset_left,
        hf.isOpen_inter_preimage hU isOpen_Iio, ⟨x, hx, hneg⟩, ?_⟩
      intro y hy
      have hyneg : f y < 0 := hy.2
      exact if_pos hyneg
    · refine ⟨U ∩ f ⁻¹' Ioi 0, .positive, inter_subset_left,
        hf.isOpen_inter_preimage hU isOpen_Ioi, ⟨x, hx, hpos⟩, ?_⟩
      intro y hy
      have hypos : 0 < f y := hy.2
      simp [comparisonSign, not_lt_of_ge hypos.le, hypos.ne']

/-- A fixed-size clipping algorithm, with its output coordinates read at
leaves and a separate continuation for each exact comparison outcome. -/
inductive ClippingDecisionTree (X Y : Type*) : ℕ → Type _ where
  | finish {n : ℕ} (output : Y → Fin n) : ClippingDecisionTree X Y n
  | step {n : ℕ} (gate : ClippingInstruction X n) (next : ClippingDecisionTree X Y (n + 1)) :
      ClippingDecisionTree X Y n
  | compare {n : ℕ} (left right : Fin n) (next : ClippingComparison → ClippingDecisionTree X Y n) :
      ClippingDecisionTree X Y n

namespace ClippingDecisionTree

variable {X Y : Type*} {n : ℕ}

open scoped Classical in
/-- Returns the comparison trace and all output coordinates on a legal
execution. An invalid division or square root returns `none`. -/
def run : {n : ℕ} → ClippingDecisionTree X Y n → (X → ℝ) → (Fin n → ℝ) →
    Option (List ClippingComparison × (Y → ℝ))
  | _, .finish output, _, history => some ([], history ∘ output)
  | _, .step gate next, input, history =>
    if gate.DefinedAt history then next.run input (Fin.cons (gate.value input history) history) else none
  | _, .compare left right next, input, history =>
    let sign := comparisonSign (history left - history right)
    ((next sign).run input history).map (fun r => (sign :: r.1, r.2))

def eval (tree : ClippingDecisionTree X Y n) (input : X → ℝ) (history : Fin n → ℝ) :
    Option (Y → ℝ) := (tree.run input history).map Prod.snd

def maximumCost : {n : ℕ} → ClippingDecisionTree X Y n → ℕ
  | _, .finish _ => 0
  | _, .step gate next => gate.cost + next.maximumCost
  | _, .compare _ _ next =>
    max (max (next .negative).maximumCost (next .equal).maximumCost) (next .positive).maximumCost + 1

private theorem comparison_cost_le (l r : Fin n) (next : ClippingComparison → ClippingDecisionTree X Y n)
    (sign : ClippingComparison) : (next sign).maximumCost ≤ (compare l r next).maximumCost := by
  apply Nat.le_trans ?_ (Nat.le_succ _)
  cases sign with
  | negative => exact (le_max_left _ _).trans (le_max_left _ _)
  | equal => exact (le_max_right _ _).trans (le_max_left _ _)
  | positive => exact le_max_right _ _

private theorem forget_prepended_trace (sign : ClippingComparison)
    (result : Option (List ClippingComparison × (Y → ℝ))) :
    (result.map (fun r => (sign :: r.1, r.2))).map Prod.snd = result.map Prod.snd := by
  cases result <;> rfl

/-- Freeze a continuation on a nonempty open subset, starting with any
regular straight-line prefix that supplies its register history. -/
theorem exists_frozenFrom [Fintype X] (tree : ClippingDecisionTree X Y n) (target : (X → ℝ) → Y → ℝ) :
    ∀ (prior : Program X n) {U : Set (X → ℝ)}, IsOpen U → U.Nonempty →
    (∀ x ∈ U, clipRegularAt x prior) → (∀ x ∈ U, tree.eval x (prior.eval x) = some (target x)) →
    ∃ (V : Set (X → ℝ)) (m : ℕ) (P : Program X m) (output : Y → Fin m) (trace : List ClippingComparison),
      V ⊆ U ∧ IsOpen V ∧ V.Nonempty ∧ (∀ x ∈ V, clipRegularAt x P) ∧
      (∀ x ∈ V, tree.run x (prior.eval x) = some (trace, target x)) ∧
      (∀ x ∈ V, P.eval x ∘ output = target x) ∧
      clippingProgramCost P ≤ clippingProgramCost prior + tree.maximumCost := by
  induction tree with
  | finish out =>
    intro prior U hU hne hreg hcorrect
    have hout (x : X → ℝ) (hx : x ∈ U) : prior.eval x ∘ out = target x :=
      Option.some.inj (hcorrect x hx)
    refine ⟨U, _, prior, out, [], Subset.rfl, hU, hne, hreg, ?_, hout, by simp [maximumCost]⟩
    intro x hx
    change some ([], prior.eval x ∘ out) = some ([], target x)
    rw [hout x hx]
  | step gate next ih =>
    intro prior U hU hne hreg hcorrect
    have hdom (x : X → ℝ) (hx : x ∈ U) : gate.DefinedAt (prior.eval x) := by
      by_contra hbad
      have h := hcorrect x hx
      simp [eval, run, hbad] at h
    obtain ⟨V, g, hVU, hV, hVne, hreg', heval, hgateCost⟩ := gate.exists_regular_push prior hU hne hreg hdom
    have hnext (x : X → ℝ) (hx : x ∈ V) : next.eval x ((prior.push g).eval x) = some (target x) := by
      rw [heval x hx]
      simpa only [eval, run, if_pos (hdom x (hVU hx))] using hcorrect x (hVU hx)
    obtain ⟨W, m, P, out, trace, hWV, hW, hWne, hP, htrace, hout, hcost⟩ :=
      ih (prior.push g) hV hVne hreg' hnext
    refine ⟨W, m, P, out, trace, hWV.trans hVU, hW, hWne, hP, ?_, hout, ?_⟩
    · intro x hx
      simpa only [run, if_pos (hdom x (hVU (hWV hx))), heval x (hWV hx)] using htrace x hx
    · have hbound : clippingProgramCost P ≤ clippingProgramCost prior + gateCost g + next.maximumCost := hcost
      change clippingProgramCost P ≤ clippingProgramCost prior + (gate.cost + next.maximumCost)
      omega
  | compare left right next ih =>
    intro prior U hU hne hreg hcorrect
    have hregister (i : Fin _) : ContinuousOn (fun x => prior.eval x i) U := fun x hx =>
      (contDiffAt_eval_of_clipRegularAt (order := 1) prior x (hreg x hx) i).continuousAt.continuousWithinAt
    obtain ⟨V, sign, hVU, hV, hVne, hsign⟩ :=
      exists_comparison_open_path hU hne ((hregister left).sub (hregister right))
    change ∀ x ∈ V, comparisonSign (prior.eval x left - prior.eval x right) = sign at hsign
    have hnext (x : X → ℝ) (hx : x ∈ V) : (next sign).eval x (prior.eval x) = some (target x) := by
      simpa only [eval, run, hsign x hx, forget_prepended_trace] using hcorrect x (hVU hx)
    obtain ⟨W, m, P, out, trace, hWV, hW, hWne, hP, htrace, hout, hcost⟩ :=
      ih sign prior hV hVne (fun x hx => hreg x (hVU hx)) hnext
    refine ⟨W, m, P, out, sign :: trace, hWV.trans hVU, hW, hWne, hP, ?_, hout, ?_⟩
    · intro x hx
      simp only [run, hsign x (hWV hx), htrace x hx, Option.map_some]
    · exact hcost.trans (Nat.add_le_add_left (comparison_cost_le left right next sign) _)

/-- Lemma 4.1. Every nonempty open set on which a finite legal tree computes
the target contains an open ball with one comparison trace and one analytic
straight-line program for the entire vector output. -/
theorem exists_frozen [Fintype X] (tree : ClippingDecisionTree X Y 0) (target : (X → ℝ) → Y → ℝ)
    {U : Set (X → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hcorrect : ∀ x ∈ U, tree.eval x Fin.elim0 = some (target x)) :
    ∃ (center : X → ℝ) (radius : ℝ) (m : ℕ) (P : Program X m) (output : Y → Fin m)
      (trace : List ClippingComparison), 0 < radius ∧ Metric.ball center radius ⊆ U ∧
      (∀ x ∈ Metric.ball center radius, clipRegularAt x P) ∧
      (∀ x ∈ Metric.ball center radius, tree.run x Fin.elim0 = some (trace, target x)) ∧
      (∀ x ∈ Metric.ball center radius, P.eval x ∘ output = target x) ∧
      (∀ x ∈ Metric.ball center radius, ∀ g, AnalyticAt ℝ (fun z => P.eval z g) x) ∧
      clippingProgramCost P ≤ tree.maximumCost := by
  obtain ⟨V, m, P, output, trace, hVU, hV, hVne, hP, htrace, hout, hcost⟩ :=
    tree.exists_frozenFrom target .empty hU hne (fun _ _ => trivial) hcorrect
  obtain ⟨center, hc⟩ := hVne
  obtain ⟨radius, hr, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hc)
  refine ⟨center, radius, m, P, output, trace, hr, hball.trans hVU,
    fun x hx => hP x (hball hx), fun x hx => htrace x (hball hx), fun x hx => hout x (hball hx),
    ?_, by simpa only [clippingProgramCost, zero_add] using hcost⟩
  intro x hx g
  exact (contDiffAt_eval_of_clipRegularAt (order := ω) P x (hP x (hball hx)) g).analyticAt

/-- The nonlinear count used by the Hessian-rank theorem is bounded by the
scalar arithmetic count of the frozen program. -/
theorem nonlinearCount_le_clippingProgramCost (P : Program X n) : P.nonlinearCount ≤ clippingProgramCost P := by
  induction P with
  | empty => exact le_rfl
  | push prior gate ih =>
    have hg : gate.nonlinearCost ≤ gateCost gate := by cases gate <;> simp [Gate.nonlinearCost, gateCost]
    exact Nat.add_le_add ih hg

end ClippingDecisionTree

end MatrixComplexity.PerExampleGradientClipping
