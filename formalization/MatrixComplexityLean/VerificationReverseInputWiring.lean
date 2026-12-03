import MatrixComplexityLean.VerificationReverseCompiler

/-!
# Input wires in the reverse program

When a source has one read node per input coordinate, its input adjoint
can be exposed directly as a wire. Emitting a fresh addition at that node
would add its contribution to an accumulator that is still zero.
-/

noncomputable section

namespace MatrixComplexity.MatrixProductVerification.ReverseCompiler

open AnalyticRank

variable {X I J R : Type*}

/-- The input coordinate read by this step, if it is an input read. -/
def ReverseStep.inputCoordinate : ReverseStep X I → Option X
  | .input _ x => some x
  | _ => none

/-- Each input coordinate has at most one source read node. -/
def Source.UniqueInputReads {n : ℕ} (P : Source X n) : Prop :=
  (P.reverseSchedule.filterMap ReverseStep.inputCoordinate).Nodup

/-- Expose a register adjoint as the input adjoint for its read node. -/
def Code.aliasInputAdjoint (c : Code X (ReversePorts X I R)) (out : I) (x : X) :
    Code X (ReversePorts X I R) := by
  classical
  exact c.view (fun
    | .inl i => .inl i
    | .inr (.inl y) => if y = x then .inl out else .inr (.inl y)
    | .inr (.inr r) => .inr (.inr r))

/-- Run the same reverse block except that input reads expose an existing
wire. The arithmetic and nonlinear cost of this view is zero. -/
def Code.emitWiredStep (c : Code X (ReversePorts X I R)) (primal : I → R) :
    ReverseStep X I → Code X (ReversePorts X I R)
  | .input out x => c.aliasInputAdjoint out x
  | step => c.emitStep primal step

def Code.emitWiredSchedule (c : Code X (ReversePorts X I R)) (primal : I → R)
    (steps : List (ReverseStep X I)) : Code X (ReversePorts X I R) :=
  steps.foldl (fun w step => w.emitWiredStep primal step) c

private theorem Code.aliasInputAdjoint_values (c : Code X (ReversePorts X I R))
    (primal : I → R) (out : I) (x : X) (input : X → ℝ)
    (hzero : c.value input (.inr (.inl x)) = 0) :
    (c.aliasInputAdjoint out x).value input = ReverseStep.run primal (c.value input) (.input out x) := by
  classical
  funext port
  cases port with
  | inl i => simp [Code.aliasInputAdjoint, ReverseStep.run, ReverseChain.accumulate]
  | inr port =>
    cases port with
    | inl y =>
      by_cases h : y = x
      · subst y
        simp [Code.aliasInputAdjoint, ReverseStep.run, ReverseChain.accumulate, hzero]
      · simp [Code.aliasInputAdjoint, ReverseStep.run, ReverseChain.accumulate, h]
    | inr r => simp [Code.aliasInputAdjoint, ReverseStep.run, ReverseChain.accumulate]

theorem Code.emitWiredStep_values (c : Code X (ReversePorts X I R)) (primal : I → R)
    (step : ReverseStep X I) (input : X → ℝ)
    (hzero : ∀ x, step.inputCoordinate = some x → c.value input (.inr (.inl x)) = 0) :
    (c.emitWiredStep primal step).value input = ReverseStep.run primal (c.value input) step := by
  cases step with
  | input out x => exact c.aliasInputAdjoint_values primal out x input (hzero x rfl)
  | drop => exact c.emitStep_values primal .drop input
  | add out a b => exact c.emitStep_values primal (.add out a b) input
  | sub out a b => exact c.emitStep_values primal (.sub out a b) input
  | mul out a b => exact c.emitStep_values primal (.mul out a b) input
  | div out a b => exact c.emitStep_values primal (.div out a b) input
  | exp out a => exact c.emitStep_values primal (.exp out a) input
  | log out a => exact c.emitStep_values primal (.log out a) input

private theorem ReverseStep.run_keeps_other_input (primal : I → R)
    (w : ReversePorts X I R → ℝ) (step : ReverseStep X I) (x : X)
    (h : step.inputCoordinate ≠ some x) :
    ReverseStep.run primal w step (.inr (.inl x)) = w (.inr (.inl x)) := by
  classical
  cases step <;> simp [ReverseStep.run, ReverseChain.accumulate]
  case input out y =>
    have hne : x ≠ y := by
      intro hxy
      subst y
      exact h rfl
    simp [hne]

/-- Earlier steps cannot give a nonzero accumulator to a still-unread
coordinate. Uniqueness lets each input step use a wire without changing
the values computed by the reverse schedule. -/
theorem Code.emitWiredSchedule_values (c : Code X (ReversePorts X I R)) (primal : I → R)
    (steps : List (ReverseStep X I)) (input : X → ℝ)
    (hd : (steps.filterMap ReverseStep.inputCoordinate).Nodup)
    (hzero : ∀ x ∈ steps.filterMap ReverseStep.inputCoordinate,
      c.value input (.inr (.inl x)) = 0) :
    (c.emitWiredSchedule primal steps).value input =
      ReverseStep.runSchedule primal (c.value input) steps := by
  induction steps generalizing c with
  | nil => rfl
  | cons step rest ih =>
    let d := c.emitWiredStep primal step
    have htail : (rest.filterMap ReverseStep.inputCoordinate).Nodup := by
      cases h : step.inputCoordinate with
      | none => simpa only [List.filterMap_cons_none h] using hd
      | some x => exact (List.nodup_cons.mp (by simpa only [List.filterMap_cons_some h] using hd)).2
    have hstep : d.value input = ReverseStep.run primal (c.value input) step := by
      apply Code.emitWiredStep_values
      intro x hx
      apply hzero x
      simp [List.filterMap_cons_some hx]
    have hrest (x : X) (hx : x ∈ rest.filterMap ReverseStep.inputCoordinate) :
        d.value input (.inr (.inl x)) = 0 := by
      rw [hstep]
      have hne : step.inputCoordinate ≠ some x := by
        intro h
        exact (List.nodup_cons.mp (by simpa only [List.filterMap_cons_some h] using hd)).1 hx
      rw [ReverseStep.run_keeps_other_input primal (c.value input) step x hne]
      apply hzero x
      cases h : step.inputCoordinate <;> simp [h, hx]
    change (d.emitWiredSchedule primal rest).value input =
      ReverseStep.runSchedule primal (ReverseStep.run primal (c.value input) step) rest
    rw [ih d htail hrest, hstep]

def ReverseStep.wiredArithmeticCost : ReverseStep X I → ℕ
  | .input .. => 0
  | step => step.arithmeticCost

@[simp] theorem ReverseStep.wiredArithmeticCost_reindex (step : ReverseStep X I) (f : I → J) :
    (step.reindex f).wiredArithmeticCost = step.wiredArithmeticCost := by
  cases step <;> rfl

private theorem Instruction.reverseStep_wiredArithmeticCost_le {n : ℕ} (g : Instruction X n)
    (out : I) (old : Fin n → I) :
    (g.reverseStep out old).wiredArithmeticCost ≤ 4 * g.toGate.arithmeticCost := by
  cases g <;> simp only [Instruction.reverseStep, Instruction.toGate, ReverseStep.wiredArithmeticCost,
    ReverseStep.arithmeticCost, Gate.arithmeticCost] <;> decide

theorem Source.reverseSchedule_wiredArithmeticCost {n : ℕ} (P : Source X n) :
    (P.reverseSchedule.map ReverseStep.wiredArithmeticCost).sum ≤ 4 * P.toProgram.arithmeticCount := by
  induction P with
  | empty => simp [Source.reverseSchedule, Source.toProgram, Program.arithmeticCount]
  | @push n prev gate ih =>
    have hg := gate.reverseStep_wiredArithmeticCost_le (0 : Fin (n + 1)) Fin.succ
    simp only [Source.reverseSchedule, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      ReverseStep.wiredArithmeticCost_reindex, Source.toProgram, Program.arithmeticCount]
    change (gate.reverseStep 0 Fin.succ).wiredArithmeticCost +
        (prev.reverseSchedule.map ReverseStep.wiredArithmeticCost).sum ≤
      4 * (prev.toProgram.arithmeticCount + gate.toGate.arithmeticCost)
    omega

theorem Code.arithmeticCount_emitWiredStep (c : Code X (ReversePorts X I R)) (primal : I → R)
    (step : ReverseStep X I) :
    (c.emitWiredStep primal step).arithmeticCount = c.arithmeticCount + step.wiredArithmeticCost := by
  cases step <;> simp [Code.emitWiredStep, Code.aliasInputAdjoint, ReverseStep.wiredArithmeticCost,
    Code.arithmeticCount_emitStep]

theorem Code.arithmeticCount_emitWiredSchedule (c : Code X (ReversePorts X I R)) (primal : I → R)
    (steps : List (ReverseStep X I)) :
    (c.emitWiredSchedule primal steps).arithmeticCount =
      c.arithmeticCount + (steps.map ReverseStep.wiredArithmeticCost).sum := by
  induction steps generalizing c with
  | nil => simp [Code.emitWiredSchedule]
  | cons step rest ih =>
    change ((c.emitWiredStep primal step).emitWiredSchedule primal rest).arithmeticCount = _
    simp only [ih, Code.arithmeticCount_emitWiredStep, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem Code.nonlinearCount_emitWiredStep (c : Code X (ReversePorts X I R)) (primal : I → R)
    (step : ReverseStep X I) :
    (c.emitWiredStep primal step).nonlinearCount = c.nonlinearCount + step.nonlinearCost := by
  cases step with
  | input out x => simp [Code.emitWiredStep, Code.aliasInputAdjoint, ReverseStep.nonlinearCost]
  | drop => exact c.nonlinearCount_emitStep primal .drop
  | add out a b => exact c.nonlinearCount_emitStep primal (.add out a b)
  | sub out a b => exact c.nonlinearCount_emitStep primal (.sub out a b)
  | mul out a b => exact c.nonlinearCount_emitStep primal (.mul out a b)
  | div out a b => exact c.nonlinearCount_emitStep primal (.div out a b)
  | exp out a => exact c.nonlinearCount_emitStep primal (.exp out a)
  | log out a => exact c.nonlinearCount_emitStep primal (.log out a)

theorem Code.nonlinearCount_emitWiredSchedule (c : Code X (ReversePorts X I R)) (primal : I → R)
    (steps : List (ReverseStep X I)) :
    (c.emitWiredSchedule primal steps).nonlinearCount =
      c.nonlinearCount + (steps.map ReverseStep.nonlinearCost).sum := by
  induction steps generalizing c with
  | nil => simp [Code.emitWiredSchedule]
  | cons step rest ih =>
    change ((c.emitWiredStep primal step).emitWiredSchedule primal rest).nonlinearCount = _
    simp only [ih, Code.nonlinearCount_emitWiredStep, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- The reverse program under the single-read input-wiring convention. -/
def Source.compileWiredReverse {n : ℕ} (P : Source X n)
    (tests : List (Fin n × Fin n)) : Code X X :=
  ((P.initReverse tests).emitWiredSchedule id P.reverseSchedule).view (fun x => .inr (.inl x))

theorem Source.compileWiredReverse_values {n : ℕ} (P : Source X n)
    (tests : List (Fin n × Fin n)) (input : X → ℝ) (h : P.UniqueInputReads) :
    (P.compileWiredReverse tests).value input = (P.compileReverse tests).value input := by
  let c := P.initReverse tests
  have hzero (x : X) (_ : x ∈ P.reverseSchedule.filterMap ReverseStep.inputCoordinate) :
      c.value input (.inr (.inl x)) = 0 := by
    simp [c, Source.initReverse, Code.zeroAdjoints]
  have hvalues := c.emitWiredSchedule_values id P.reverseSchedule input h hzero
  funext x
  change (c.emitWiredSchedule id P.reverseSchedule).value input (.inr (.inl x)) =
    (c.emitSchedule id P.reverseSchedule).value input (.inr (.inl x))
  rw [hvalues, Code.emitSchedule_values]

theorem Source.compileWiredReverse_arithmeticCount {n : ℕ} (P : Source X n)
    (tests : List (Fin n × Fin n)) :
    (P.compileWiredReverse tests).arithmeticCount ≤
      5 * P.toProgram.arithmeticCount + 3 * tests.length := by
  have hg := P.reverseSchedule_wiredArithmeticCost
  have hs := (Code.ofProgram P.toProgram).seedAdjoints_cost id tests
  simp only [Source.compileWiredReverse, Source.initReverse, Code.arithmeticCount_view,
    Code.arithmeticCount_emitWiredSchedule, Code.arithmeticCount_zeroAdjoints, hs.2,
    Code.arithmeticCount_ofProgram]
  omega

theorem Source.compileWiredReverse_nonlinearCount {n : ℕ} (P : Source X n)
    (tests : List (Fin n × Fin n)) :
    (P.compileWiredReverse tests).nonlinearCount ≤ 3 * P.toProgram.nonlinearCount := by
  have hg := P.reverseSchedule_cost
  have hs := (Code.ofProgram P.toProgram).seedAdjoints_cost id tests
  simp only [Source.compileWiredReverse, Source.initReverse, Code.nonlinearCount_view,
    Code.nonlinearCount_emitWiredSchedule, Code.nonlinearCount_zeroAdjoints, hs.1,
    Code.nonlinearCount_ofProgram]
  omega

/-- The exact arithmetic-cost compiler computes the seeded transpose of the
forward differential under the single-read input-wiring convention. -/
theorem Source.compileWiredReverse_spec [DecidableEq X] {n : ℕ} (P : Source X n)
    (tests : List (Fin n × Fin n)) (input : X → ℝ) (x : X) (h : P.UniqueInputReads) :
    (P.compileWiredReverse tests).value input x =
      (P.toTape input).reverse (ReverseChain.seed (P.toProgram.eval input) tests) x := by
  rw [P.compileWiredReverse_values tests input h]
  exact P.compileReverse_values tests input x

theorem Source.dot_compileWiredReverse [Fintype X] [DecidableEq X] {n : ℕ} (P : Source X n)
    (tests : List (Fin n × Fin n)) (input tangent : X → ℝ) (h : P.UniqueInputReads) :
    ReverseChain.dot ((P.compileWiredReverse tests).value input) tangent =
      ReverseChain.residualDerivative (P.toProgram.eval input) ((P.toTape input).tangents tangent)
        tests := by
  rw [P.compileWiredReverse_values tests input h]
  exact P.dot_compileReverse tests input tangent

/-! ## Regularity of the wired program -/

private theorem Code.emitWiredStep_keeps_primal (c : Code X (ReversePorts X I R))
    (primal : I → R) (step : ReverseStep X I) (input : X → ℝ) (r : R) :
    (c.emitWiredStep primal step).value input (.inr (.inr r)) = c.value input (.inr (.inr r)) := by
  cases step <;> simp [Code.emitWiredStep, Code.aliasInputAdjoint, Code.emitStep_values]

private theorem Code.regularAt_emitWiredStep (c : Code X (ReversePorts X I R))
    (primal : I → R) (step : ReverseStep X I) (input : X → ℝ) :
    (c.emitWiredStep primal step).RegularAt input ↔ c.RegularAt input ∧
      step.DivisorsOK (fun i => c.value input (.inr (.inr (primal i)))) := by
  cases step <;> simp [Code.emitWiredStep, Code.aliasInputAdjoint, Code.regularAt_emitStep,
    ReverseStep.DivisorsOK]

private theorem Code.regularAt_emitWiredSchedule (c : Code X (ReversePorts X I R))
    (primal : I → R) (input : X → ℝ) (steps : List (ReverseStep X I))
    (hc : c.RegularAt input)
    (hsteps : ∀ g ∈ steps, g.DivisorsOK (fun i => c.value input (.inr (.inr (primal i))))) :
    (c.emitWiredSchedule primal steps).RegularAt input := by
  induction steps generalizing c with
  | nil => exact hc
  | cons step rest ih =>
    change ((c.emitWiredStep primal step).emitWiredSchedule primal rest).RegularAt input
    refine ih _ ((Code.regularAt_emitWiredStep c primal step input).mpr ⟨hc, hsteps step (by simp)⟩) ?_
    intro g hg
    simp only [Code.emitWiredStep_keeps_primal]
    exact hsteps g (List.mem_cons_of_mem _ hg)

theorem Source.compileWiredReverse_regularAt {n : ℕ} (P : Source X n)
    (tests : List (Fin n × Fin n)) (input : X → ℝ)
    (h : P.toProgram.StandardRegularAt input) :
    (P.compileWiredReverse tests).program.StandardRegularAt input := by
  let c := P.initReverse tests
  have hs := (Code.ofProgram P.toProgram).seedAdjoints_values id tests input
  have hprimal : (fun i => c.value input (.inr (.inr (id i)))) = P.toProgram.eval input := by
    funext i
    simp [c, Source.initReverse, Code.zeroAdjoints, hs.2]
  have hc : c.RegularAt input := by
    simpa [c, Source.initReverse] using h
  change (c.emitWiredSchedule id P.reverseSchedule).RegularAt input
  apply Code.regularAt_emitWiredSchedule _ _ _ _ hc
  rw [hprimal]
  exact P.reverseSchedule_divisorsOK input h

end MatrixComplexity.MatrixProductVerification.ReverseCompiler
