import MatrixComplexityLean.VerificationReverseInputWiring

/-!
# Sharing repeated input reads

Every read after the first can reuse the first input wire. The normalization
exposes every original wire, preserves its primal and tangent values, and
preserves the counts of the original arithmetic operations.
-/

noncomputable section

namespace MatrixComplexity.MatrixProductVerification.ReverseCompiler

open AnalyticRank

variable {X I J : Type*}

private def Instruction.reindexInput {n m : ℕ} (f : Fin n → Fin m) :
    Instruction X n → Instruction X m
  | .constant c => .constant c
  | .input x => .input x
  | .add a b => .add (f a) (f b)
  | .sub a b => .sub (f a) (f b)
  | .mul a b => .mul (f a) (f b)
  | .div a b => .div (f a) (f b)
  | .exp a => .exp (f a)
  | .log a => .log (f a)

private def Instruction.inputRead {n : ℕ} : Instruction X n → Option X
  | .input x => some x
  | _ => none

private def Source.inputCoordinates {n : ℕ} (P : Source X n) : List X :=
  P.reverseSchedule.filterMap ReverseStep.inputCoordinate

@[simp] private theorem ReverseStep.inputCoordinate_reindex (step : ReverseStep X I)
    (f : I → J) : (step.reindex f).inputCoordinate = step.inputCoordinate := by
  cases step <;> rfl

private theorem Source.inputCoordinates_push {n : ℕ} (P : Source X n) (g : Instruction X n) :
    (P.push g).inputCoordinates = match g.inputRead with
      | none => P.inputCoordinates
      | some x => x :: P.inputCoordinates := by
  have hmap : (P.reverseSchedule.map (ReverseStep.reindex Fin.succ)).filterMap
        ReverseStep.inputCoordinate = P.inputCoordinates := by
    rw [List.filterMap_map]
    simp [Source.inputCoordinates]
  change (g.reverseStep 0 Fin.succ :: P.reverseSchedule.map (ReverseStep.reindex Fin.succ)).filterMap
    ReverseStep.inputCoordinate = _
  rw [List.filterMap_cons, hmap]
  cases g <;> rfl

private theorem Source.eval_push_succ {n : ℕ} (P : Source X n) (g : Instruction X n)
    (input : X → ℝ) (i : Fin n) :
    (P.push g).toProgram.eval input i.succ = P.toProgram.eval input i := by
  simp only [Source.toProgram, Program.eval, Program.runWith, Fin.cons_succ]

private theorem Source.eval_push_zero {n : ℕ} (P : Source X n) (g : Instruction X n)
    (input : X → ℝ) :
    (P.push g).toProgram.eval input 0 =
      g.toGate.runWith id input (· + ·) (· - ·) Unary.value Binary.value
        (P.toProgram.eval input) := by
  simp only [Source.toProgram, Program.eval, Program.runWith, Fin.cons_zero]

private theorem Source.tangents_push_succ {n : ℕ} (P : Source X n) (g : Instruction X n)
    (input tangent : X → ℝ) (i : Fin n) :
    ((P.push g).toTape input).tangents tangent i.succ = (P.toTape input).tangents tangent i := by
  simp only [Source.toTape, ReverseChain.Tape.tangents, Fin.cons_succ]

private theorem Source.tangents_push_zero {n : ℕ} (P : Source X n) (g : Instruction X n)
    (input tangent : X → ℝ) :
    ((P.push g).toTape input).tangents tangent 0 =
      (g.tapeStep (P.toProgram.eval input)).tangent tangent ((P.toTape input).tangents tangent) := by
  simp only [Source.toTape, ReverseChain.Tape.tangents, Fin.cons_zero]

private theorem Source.exists_inputWire {n : ℕ} (P : Source X n) (x : X)
    (hx : x ∈ P.inputCoordinates) :
    ∃ i : Fin n, (∀ input, P.toProgram.eval input i = input x) ∧
      (∀ input tangent, (P.toTape input).tangents tangent i = tangent x) := by
  induction P with
  | empty => simp [Source.inputCoordinates, Source.reverseSchedule] at hx
  | @push n prev gate ih =>
    have lift (h : x ∈ prev.inputCoordinates) :
        ∃ i : Fin (n + 1), (∀ input, (prev.push gate).toProgram.eval input i = input x) ∧
          (∀ input tangent, ((prev.push gate).toTape input).tangents tangent i = tangent x) := by
      obtain ⟨i, heval, htangent⟩ := ih h
      exact ⟨i.succ, fun input => (prev.eval_push_succ gate input i).trans (heval input),
        fun input tangent => (prev.tangents_push_succ gate input tangent i).trans (htangent input tangent)⟩
    rw [Source.inputCoordinates_push] at hx
    cases gate with
    | input y =>
      rcases List.mem_cons.mp hx with hxy | hprev
      · subst y
        exact ⟨0, fun input => by simp [Source.eval_push_zero, Instruction.toGate, Gate.runWith],
          fun input tangent => by
            simp [Source.tangents_push_zero, Instruction.tapeStep, ReverseChain.Step.tangent]⟩
      · exact lift hprev
    | constant _ => exact lift hx
    | add _ _ => exact lift hx
    | sub _ _ => exact lift hx
    | mul _ _ => exact lift hx
    | div _ _ => exact lift hx
    | exp _ => exact lift hx
    | log _ => exact lift hx

@[simp] private theorem Instruction.arithmeticCost_reindexInput {n m : ℕ} (g : Instruction X n)
    (f : Fin n → Fin m) : (g.reindexInput f).toGate.arithmeticCost = g.toGate.arithmeticCost := by
  cases g <;> rfl

@[simp] private theorem Instruction.nonlinearCost_reindexInput {n m : ℕ} (g : Instruction X n)
    (f : Fin n → Fin m) : (g.reindexInput f).toGate.nonlinearCost = g.toGate.nonlinearCost := by
  cases g <;> rfl

private def Instruction.RegularAtValues {n : ℕ} (values : Fin n → ℝ) : Instruction X n → Prop
  | .div _ b => values b ≠ 0
  | .log a => 0 < values a
  | _ => True

private theorem Source.regularAt_push_iff {n : ℕ} (P : Source X n) (g : Instruction X n)
    (input : X → ℝ) : (P.push g).toProgram.StandardRegularAt input ↔
      P.toProgram.StandardRegularAt input ∧ g.RegularAtValues (P.toProgram.eval input) := by
  have hdiv : Binary.div ≠ Binary.mul := by
    intro e
    have h := congrFun (congrFun (congrArg Binary.value e) (1 : ℝ)) (2 : ℝ)
    norm_num [Binary.div, Binary.mul] at h
  have hlog : Unary.log ≠ Unary.exp := by
    intro e
    have h := congrFun (congrArg Unary.value e) (0 : ℝ)
    simp [Unary.log, Unary.exp] at h
  cases g <;> simp [Source.toProgram, Program.StandardRegularAt, Instruction.toGate,
    Instruction.RegularAtValues, hdiv, hlog]

/-- A normalized source, together with wires for all original registers. -/
structure Source.InputNormalization {n : ℕ} (P : Source X n) where
  length : ℕ
  source : Source X length
  wire : Fin n → Fin length
  unique : source.UniqueInputReads
  eval_eq : ∀ input i, source.toProgram.eval input (wire i) = P.toProgram.eval input i
  tangent_eq : ∀ input tangent i,
    (source.toTape input).tangents tangent (wire i) = (P.toTape input).tangents tangent i
  arithmetic_eq : source.toProgram.arithmeticCount = P.toProgram.arithmeticCount
  nonlinear_eq : source.toProgram.nonlinearCount = P.toProgram.nonlinearCount
  regular : ∀ input, P.toProgram.StandardRegularAt input → source.toProgram.StandardRegularAt input

private def Source.InputNormalization.append {n : ℕ} {P : Source X n}
    (N : P.InputNormalization) (g : Instruction X n)
    (fresh : ∀ x, g.inputRead = some x → x ∉ N.source.inputCoordinates) :
    (P.push g).InputNormalization := by
  refine ⟨N.length + 1, N.source.push (g.reindexInput N.wire),
    Fin.cons 0 (fun i => (N.wire i).succ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (N.source.push (g.reindexInput N.wire)).inputCoordinates.Nodup
    have hprev : N.source.inputCoordinates.Nodup := N.unique
    cases g <;> simp [Source.inputCoordinates_push, Instruction.reindexInput, Instruction.inputRead, hprev]
    case input x => exact fresh x rfl
  · intro input i
    refine Fin.cases ?_ (fun j => ?_) i
    · cases g <;> simp [Source.eval_push_zero, Instruction.reindexInput, Instruction.toGate,
        Gate.runWith, N.eval_eq]
    · simp [Source.eval_push_succ, N.eval_eq]
  · intro input tangent i
    refine Fin.cases ?_ (fun j => ?_) i
    · cases g <;> simp [Source.tangents_push_zero, Instruction.reindexInput, Instruction.tapeStep,
        ReverseChain.Step.tangent, N.eval_eq, N.tangent_eq]
    · simp [Source.tangents_push_succ, N.tangent_eq]
  · simp only [Source.toProgram, Program.arithmeticCount, Instruction.arithmeticCost_reindexInput,
      N.arithmetic_eq]
  · simp only [Source.toProgram, Program.nonlinearCount, Instruction.nonlinearCost_reindexInput,
      N.nonlinear_eq]
  · intro input h
    rw [Source.regularAt_push_iff] at h ⊢
    refine ⟨N.regular input h.1, ?_⟩
    cases g <;> simpa [Instruction.reindexInput, Instruction.RegularAtValues, N.eval_eq] using h.2

private def Source.InputNormalization.reuse {n : ℕ} {P : Source X n}
    (N : P.InputNormalization) (x : X) (i : Fin N.length)
    (heval : ∀ input, N.source.toProgram.eval input i = input x)
    (htangent : ∀ input tangent, (N.source.toTape input).tangents tangent i = tangent x) :
    (P.push (.input x)).InputNormalization := by
  refine ⟨N.length, N.source, Fin.cons i N.wire, N.unique, ?_, ?_, ?_, ?_, ?_⟩
  · intro input g
    refine Fin.cases ?_ (fun j => ?_) g
    · simp [Source.eval_push_zero, Instruction.toGate, Gate.runWith, heval]
    · simp [Source.eval_push_succ, N.eval_eq]
  · intro input tangent g
    refine Fin.cases ?_ (fun j => ?_) g
    · simp [Source.tangents_push_zero, Instruction.tapeStep, ReverseChain.Step.tangent, htangent]
    · simp [Source.tangents_push_succ, N.tangent_eq]
  · simpa [Source.toProgram, Program.arithmeticCount, Instruction.toGate, Gate.arithmeticCost]
      using N.arithmetic_eq
  · simpa [Source.toProgram, Program.nonlinearCount, Instruction.toGate, Gate.nonlinearCost]
      using N.nonlinear_eq
  · intro input h
    exact N.regular input ((Source.regularAt_push_iff _ _ _).mp h).1

/-- Repeated reads can share a representative while preserving each original
wire's value and tangent and the operation counts. -/
theorem Source.exists_inputNormalization {n : ℕ} (P : Source X n) : Nonempty P.InputNormalization := by
  classical
  induction P with
  | empty =>
    exact ⟨⟨0, .empty, id, by simp [Source.UniqueInputReads, Source.reverseSchedule],
      fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, fun _ h => h⟩⟩
  | @push n prev g ih =>
    obtain ⟨N⟩ := ih
    cases g
    case input x =>
      by_cases hx : x ∈ N.source.inputCoordinates
      · obtain ⟨i, heval, htangent⟩ := N.source.exists_inputWire x hx
        exact ⟨N.reuse x i heval htangent⟩
      · refine ⟨N.append (.input x) ?_⟩
        intro y hy
        have hxy : x = y := Option.some.inj hy
        simpa only [← hxy] using hx
    all_goals exact ⟨N.append _ (fun _ h => by simp [Instruction.inputRead] at h)⟩

private theorem dot_inputBasis [Fintype X] [DecidableEq X] (w : X → ℝ) (x : X) :
    ReverseChain.dot w (fun y => if y = x then 1 else 0) = w x := by
  unfold ReverseChain.dot
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

/-- The general reverse specification is realizable with the arithmetic
and nonlinear bounds of Lemma 3.4. Repeated reads reuse input wires before
compilation, including reads that appear as operands of residual tests. -/
theorem Source.exists_exactReverse [Fintype X] [DecidableEq X] {n : ℕ}
    (P : Source X n) (tests : List (Fin n × Fin n)) :
    ∃ C : Code X X,
      C.arithmeticCount ≤ 5 * P.toProgram.arithmeticCount + 3 * tests.length ∧
      C.nonlinearCount ≤ 3 * P.toProgram.nonlinearCount ∧
      (∀ input, C.value input = (P.compileReverse tests).value input) ∧
      (∀ input, P.toProgram.StandardRegularAt input → C.RegularAt input) := by
  obtain ⟨N⟩ := P.exists_inputNormalization
  let mapped := tests.map fun e => (N.wire e.1, N.wire e.2)
  refine ⟨N.source.compileWiredReverse mapped, ?_, ?_, ?_, ?_⟩
  · simpa only [mapped, List.length_map, N.arithmetic_eq] using
      N.source.compileWiredReverse_arithmeticCount mapped
  · simpa only [N.nonlinear_eq] using N.source.compileWiredReverse_nonlinearCount mapped
  · intro input
    funext x
    let basis : X → ℝ := fun y => if y = x then 1 else 0
    have hres : ReverseChain.residualDerivative (N.source.toProgram.eval input)
        ((N.source.toTape input).tangents basis) mapped =
        ReverseChain.residualDerivative (P.toProgram.eval input) ((P.toTape input).tangents basis) tests := by
      simp [ReverseChain.residualDerivative, mapped, List.map_map, Function.comp_def,
        N.eval_eq, N.tangent_eq]
    have hdot := (N.source.dot_compileWiredReverse mapped input basis N.unique).trans
      (hres.trans (P.dot_compileReverse tests input basis).symm)
    simpa only [basis, dot_inputBasis] using hdot
  · intro input h
    exact N.source.compileWiredReverse_regularAt mapped input (N.regular input h)

end MatrixComplexity.MatrixProductVerification.ReverseCompiler
