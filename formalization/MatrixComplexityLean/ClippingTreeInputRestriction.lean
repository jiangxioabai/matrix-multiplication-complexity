import MatrixComplexityLean.ClippingTreePaths

/-!
# Free-coordinate input restrictions for clipping trees

A hard input family specifies that each original input is a free coordinate
or a constant. Substituting those loads preserves the register indices,
comparison trace, legality, vector output, and scalar cost. The regular path
theorem therefore applies in the free coordinate space of the family.
-/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping

open MatrixProductVerification.AnalyticRank Set

variable {X Z Y : Type*} {n : ℕ}

/-- Assemble the original input by evaluating the coordinate or constant
specified by its free-coordinate chart. -/
def clippingInputAssembly (chart : X → Z ⊕ ℝ) (input : Z → ℝ) : X → ℝ :=
  fun i => Sum.elim input id (chart i)

namespace ClippingInstruction

/-- Substitute only input loads. The arithmetic instructions retain their
original operand references. -/
def restrictInputs (chart : X → Z ⊕ ℝ) : ClippingInstruction X n → ClippingInstruction Z n
  | .constant value => .constant value
  | .input index =>
    match chart index with
    | .inl free => .input free
    | .inr value => .constant value
  | .add left right => .add left right
  | .sub left right => .sub left right
  | .mul left right => .mul left right
  | .div numerator denominator => .div numerator denominator
  | .sqrt radicand => .sqrt radicand

@[simp] theorem cost_restrictInputs (chart : X → Z ⊕ ℝ) (gate : ClippingInstruction X n) :
    (gate.restrictInputs chart).cost = gate.cost := by
  cases gate with
  | input index => cases h : chart index <;> simp [restrictInputs, h, cost, toGate] <;> rfl
  | constant _ | add _ _ | sub _ _ | mul _ _ | div _ _ | sqrt _ => rfl

@[simp] theorem definedAt_restrictInputs (chart : X → Z ⊕ ℝ) (gate : ClippingInstruction X n)
    (history : Fin n → ℝ) :
    (gate.restrictInputs chart).DefinedAt history ↔ gate.DefinedAt history := by
  cases gate with
  | input index => cases h : chart index <;> simp [restrictInputs, h, DefinedAt]
  | constant _ | add _ _ | sub _ _ | mul _ _ | div _ _ | sqrt _ => rfl

@[simp] theorem value_restrictInputs (chart : X → Z ⊕ ℝ) (gate : ClippingInstruction X n)
    (input : Z → ℝ) (history : Fin n → ℝ) :
    (gate.restrictInputs chart).value input history = gate.value (clippingInputAssembly chart input) history := by
  cases gate with
  | input index =>
    cases h : chart index <;> simp [restrictInputs, h, value, toGate, Gate.runWith, clippingInputAssembly]
  | constant _ | add _ _ | sub _ _ | mul _ _ | div _ _ | sqrt _ => rfl

end ClippingInstruction

namespace ClippingDecisionTree

/-- Restrict all input loads while preserving the tree and its registers. -/
def restrictInputs (chart : X → Z ⊕ ℝ) :
    {n : ℕ} → ClippingDecisionTree X Y n → ClippingDecisionTree Z Y n
  | _, .finish out => .finish out
  | _, .step gate next => .step (gate.restrictInputs chart) (next.restrictInputs chart)
  | _, .compare left right next => .compare left right (fun s => (next s).restrictInputs chart)

@[simp] theorem maximumCost_restrictInputs (chart : X → Z ⊕ ℝ) (tree : ClippingDecisionTree X Y n) :
    (tree.restrictInputs chart).maximumCost = tree.maximumCost := by
  induction tree with
  | finish _ => rfl
  | step gate next ih => simp only [restrictInputs, maximumCost, ClippingInstruction.cost_restrictInputs, ih]
  | compare left right next ih => simp only [restrictInputs, maximumCost, ih]

/-- The restricted tree has the same legal executions as the original tree
on the assembled input. Returning `none` and the complete successful result
are both preserved. -/
@[simp] theorem run_restrictInputs (chart : X → Z ⊕ ℝ) (tree : ClippingDecisionTree X Y n)
    (input : Z → ℝ) : ∀ history : Fin n → ℝ,
    (tree.restrictInputs chart).run input history = tree.run (clippingInputAssembly chart input) history := by
  induction tree with
  | finish _ =>
    intro history
    rfl
  | step gate next ih =>
    intro history
    simp only [restrictInputs, run, ClippingInstruction.definedAt_restrictInputs,
      ClippingInstruction.value_restrictInputs, ih]
    split_ifs with ha hb hb
    · rfl
    · exact (hb ((ClippingInstruction.definedAt_restrictInputs _ _ _).mp ha)).elim
    · exact (ha ((ClippingInstruction.definedAt_restrictInputs _ _ _).mpr hb)).elim
    · rfl
  | compare left right next ih =>
    intro history
    simp only [restrictInputs, run, ih]

@[simp] theorem eval_restrictInputs (chart : X → Z ⊕ ℝ) (tree : ClippingDecisionTree X Y n)
    (input : Z → ℝ) (history : Fin n → ℝ) :
    (tree.restrictInputs chart).eval input history = tree.eval (clippingInputAssembly chart input) history := by
  simp only [eval, run_restrictInputs]

/-- A correct ambient tree gives a regular analytic path on a ball in the
free input coordinates, retaining the ambient comparison trace and cost. -/
theorem exists_frozen_on_input_chart [Fintype Z] (tree : ClippingDecisionTree X Y 0)
    (chart : X → Z ⊕ ℝ) (target : (Z → ℝ) → Y → ℝ)
    {U : Set (Z → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hcorrect : ∀ x ∈ U, tree.eval (clippingInputAssembly chart x) Fin.elim0 = some (target x)) :
    ∃ (center : Z → ℝ) (radius : ℝ) (m : ℕ) (P : Program Z m) (output : Y → Fin m)
      (trace : List ClippingComparison), 0 < radius ∧ Metric.ball center radius ⊆ U ∧
      (∀ x ∈ Metric.ball center radius, clipRegularAt x P) ∧
      (∀ x ∈ Metric.ball center radius,
        tree.run (clippingInputAssembly chart x) Fin.elim0 = some (trace, target x)) ∧
      (∀ x ∈ Metric.ball center radius, P.eval x ∘ output = target x) ∧
      (∀ x ∈ Metric.ball center radius, ∀ g, AnalyticAt ℝ (fun z => P.eval z g) x) ∧
      clippingProgramCost P ≤ tree.maximumCost := by
  have hreduced (x : Z → ℝ) (hx : x ∈ U) :
      (tree.restrictInputs chart).eval x Fin.elim0 = some (target x) := by
    simpa only [eval_restrictInputs] using hcorrect x hx
  obtain ⟨center, radius, m, P, output, trace, hrad, hsub, hreg, htrace, hout, hanalytic, hcost⟩ :=
    (tree.restrictInputs chart).exists_frozen target hU hne hreduced
  exact ⟨center, radius, m, P, output, trace, hrad, hsub, hreg,
    fun x hx => by simpa only [run_restrictInputs] using htrace x hx,
    hout, hanalytic, by simpa only [maximumCost_restrictInputs] using hcost⟩

end ClippingDecisionTree

end MatrixComplexity.PerExampleGradientClipping
