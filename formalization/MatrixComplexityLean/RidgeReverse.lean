import MatrixComplexityLean.RidgeNormalize
import MatrixComplexityLean.VerificationReverseGradient

/-! # One output seed and the factor-five reverse bound -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open MatrixProductVerification.ReverseCompiler MatrixProductVerification.ReverseChain

variable {n s : ℕ}

open private Code.regularAt_emitWiredSchedule from MatrixComplexityLean.VerificationReverseInputWiring
open private sourceTape_eq_differentialTape from MatrixComplexityLean.VerificationReverseGradient

variable (P : Source X n) (o : Fin n)

def seedOne : Code X (ReversePorts X (Fin n) (Fin n)) :=
  (((Code.ofProgram P.toProgram).constantWire 0).constantWire 1).view fun
    | .inl i => if i = o then none else some none
    | .inr (.inl _) => some none
    | .inr (.inr i) => some (some i)

def backward : Code X X :=
  ((seedOne P o).emitWiredSchedule id P.reverseSchedule).view (fun x => .inr (.inl x))

theorem backward_cost : (backward P o).arithmeticCount ≤ 5 * P.toProgram.arithmeticCount := by
  have hs := P.reverseSchedule_wiredArithmeticCost
  simp only [backward,Code.arithmeticCount_view,Code.arithmeticCount_emitWiredSchedule]
  have he : (seedOne P o).arithmeticCount = P.toProgram.arithmeticCount := by
    simp [seedOne,Code.constantWire,Gate.arithmeticCost]
  omega

theorem backward_unary : transCount (backward P o).program = transCount P.toProgram := by
  change transCount ((seedOne P o).emitWiredSchedule id P.reverseSchedule).program = _
  rw [reverse_schedule_no_unary]
  rfl

theorem seed_primal (x : Data X) (i : Fin n) :
    (seedOne P o).value x (.inr (.inr i)) = P.toProgram.eval x i := by simp [seedOne]

theorem backward_reg (x : Data X) (h : P.toProgram.StandardRegularAt x) :
    (backward P o).RegularAt x := by
  have hc : (seedOne P o).RegularAt x := by simpa [seedOne] using h
  apply Code.regularAt_emitWiredSchedule _ _ _ _ hc
  simpa only [seed_primal,id] using P.reverseSchedule_divisorsOK x h

variable [DecidableEq X] [Fintype X]

theorem backward_dot (x v : Data X) (hu : P.UniqueInputReads) :
    dot ((backward P o).value x) v = (P.toTape x).tangents v o := by
  let c := seedOne P o
  have hz (a : X) : c.value x (.inr (.inl a)) = 0 := by simp [c,seedOne]
  have he : (backward P o).value x = (P.toTape x).reverse (fun i => c.value x (.inl i)) := by
    funext a
    change (c.emitWiredSchedule id P.reverseSchedule).value x (.inr (.inl a)) = _
    rw [c.emitWiredSchedule_values _ _ _ hu (fun a _ => hz a),
      P.runSchedule_eq_reverse x id _ (seed_primal P o x),hz,zero_add]
  rw [he,Tape.dot_reverse,dot,Fintype.sum_eq_single o]
  · simp [c,seedOne]
  · intro i hi; simp [c,seedOne,hi]

theorem backward_spec (P : Source X n) (o : Fin n) :
    ∃ C : Code X X, C.arithmeticCount ≤ 5 * P.toProgram.arithmeticCount ∧
      transCount C.program = transCount P.toProgram ∧
      ∀ x, P.toProgram.StandardRegularAt x → C.RegularAt x ∧
      ∀ v : Data X, HasDerivAt (fun t => P.toProgram.eval (fun i => x i + t*v i) o)
        (dot (C.value x) v) 0 := by
  obtain ⟨N,hN⟩ := normalized P
  refine ⟨backward N.source (N.wire o),?_,(backward_unary _ _).trans hN,
    fun x hx => ⟨backward_reg _ _ _ (N.regular x hx),?_⟩⟩
  · rw [← N.arithmetic_eq]
    exact backward_cost _ _
  · intro v
    rw [backward_dot _ _ _ _ N.unique,N.tangent_eq,sourceTape_eq_differentialTape]
    exact P.toProgram.hasDerivAt_eval_differentialTape x v
      (P.toProgram.hasDerivativeDataAt_of_standardRegularAt x hx) o

end MatrixComplexity.RidgePrediction
