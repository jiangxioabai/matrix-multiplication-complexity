import MatrixComplexityLean.RidgeTasks
import MatrixComplexityLean.VerificationInputNormalization

/-! # Normalization and the transcendental count of a reverse program -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open MatrixProductVerification.ReverseCompiler MatrixProductVerification.ReverseChain

variable {n s : ℕ}

open private Source.InputNormalization.append Source.InputNormalization.reuse
  Instruction.reindexInput Instruction.inputRead Source.inputCoordinates Source.exists_inputWire
  from MatrixComplexityLean.VerificationInputNormalization

theorem normalized (P : Source X n) :
    ∃ N : P.InputNormalization, transCount N.source.toProgram = transCount P.toProgram := by
  classical
  induction P with
  | empty =>
    exact ⟨⟨0,.empty,id,by simp [Source.UniqueInputReads,Source.reverseSchedule],
      fun _ _ => rfl,fun _ _ _ => rfl,rfl,rfl,fun _ h => h⟩,rfl⟩
  | @push n prev g ih =>
    obtain ⟨N,hN⟩ := ih
    have ha (fresh : ∀ x, Instruction.inputRead g = some x → x ∉ Source.inputCoordinates N.source) :
        transCount (Source.InputNormalization.append N g fresh).source.toProgram = transCount (prev.push g).toProgram := by
      change transCount (N.source.push (Instruction.reindexInput N.wire g)).toProgram = _
      simp only [Source.toProgram,transCount,hN]
      cases g <;> rfl
    by_cases hf : ∀ x, Instruction.inputRead g = some x → x ∉ Source.inputCoordinates N.source
    · exact ⟨_,ha hf⟩
    push Not at hf
    obtain ⟨x,hx,hc⟩ := hf
    have hg : g = .input x := by cases g <;> simp [Instruction.inputRead] at hx <;> simp [hx]
    subst g
    obtain ⟨i,he,ht⟩ := Source.exists_inputWire N.source x hc
    refine ⟨Source.InputNormalization.reuse N x i he ht,?_⟩
    change transCount N.source.toProgram = _
    simp [Source.toProgram,transCount,hN,Instruction.toGate,unaryCharge]

theorem reverse_no_unary (c : Code X (ReversePorts X I J)) (p : I → J)
    (g : ReverseStep X I) :
    transCount (c.emitWiredStep p g).program = transCount c.program := by
  cases g <;> simp [Code.emitWiredStep, Code.aliasInputAdjoint, Code.emitStep,Code.finishBinary,
    Code.finishUnary,Code.adjustAtPort,Code.adjust,Code.reverseAdd,Code.reverseMul,Code.reverseDiv,
    Code.reverseExp,Code.reverseLog,Code.twoView,Code.addWire,Code.subWire,Code.mulWire,Code.divWire,
    Code.view,Code.append,transCount,unaryCharge]

theorem reverse_schedule_no_unary (c : Code X (ReversePorts X I J)) (p : I → J)
    (steps : List (ReverseStep X I)) :
    transCount (c.emitWiredSchedule p steps).program = transCount c.program := by
  induction steps generalizing c with
  | nil => rfl
  | cons g steps ih => exact (ih (c.emitWiredStep p g)).trans (reverse_no_unary _ _ _)

end MatrixComplexity.RidgePrediction
