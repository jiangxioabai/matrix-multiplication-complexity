import MatrixComplexityLean.ArithmeticInputCode
import MatrixComplexityLean.DeltaBlockTriangularCircuit
import MatrixComplexityLean.DeltaChunkPadding

/-!
# A triangular inverse program for arbitrary chunk lengths

The padded inverse circuit reads each original entry from its input wire. One zero wire
supplies all cross-block entries, and the extra diagonal entries read one identity wire.
Selecting the leading output block is a reindexing of the result ports.
-/

noncomputable section

namespace MatrixComplexity.DeltaRule

open ArithmeticInputCode MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler

private def paddingInputCode (r : ℕ) : Code (Fin r × Fin r) (Fin 2 ⊕ (Fin r × Fin r)) :=
  (((inputCode (Fin r × Fin r)).constantWire 0).constantWire 1).twoView

private theorem paddingInputCode_work (r : ℕ) : (paddingInputCode r).arithmeticCount = 0 := by
  simp [paddingInputCode, Code.twoView, Code.constantWire, Gate.arithmeticCost]

private theorem paddingInputCode_depth (r : ℕ) : (paddingInputCode r).program.depth = 0 := by
  simp [paddingInputCode, Code.twoView, Code.constantWire, Gate.wireDepth, Gate.runWith]

private theorem paddingInputCode_divisionFree (r : ℕ) : (paddingInputCode r).DivisionFree := by
  simp [paddingInputCode, Code.twoView]

private def paddingPorts (r : ℕ) : Matrix (Fin r ⊕ Fin (paddedChunkLength r - r))
    (Fin r ⊕ Fin (paddedChunkLength r - r)) (Fin 2 ⊕ (Fin r × Fin r)) :=
  Matrix.fromBlocks (Matrix.of fun i j => .inr (i, j)) (Matrix.of fun _ _ => .inl 0) (Matrix.of fun _ _ => .inl 0)
    (Matrix.of fun i j => if i = j then .inl 1 else .inl 0)

private def paddingRead (r : ℕ) : PowerTwoMatrixEntry (Nat.clog 2 r) → Fin 2 ⊕ (Fin r × Fin r) :=
  fun p => paddingPorts r ((paddedChunkIndex r).symm p.1) ((paddedChunkIndex r).symm p.2)

private theorem paddingRead_value (r : ℕ) (M : Matrix (Fin r) (Fin r) ℝ) :
    (paddingInputCode r).value (fun p => M p.1 p.2) ∘ paddingRead r =
      fun p => padChunkMatrix M p.1 p.2 := by
  let input : Fin r × Fin r → ℝ := fun p => M p.1 p.2
  have hblocks : (fun i j => (paddingInputCode r).value input (paddingPorts r i j)) =
      Matrix.fromBlocks M 0 0 (1 : Matrix (Fin (paddedChunkLength r - r))
        (Fin (paddedChunkLength r - r)) ℝ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [paddingPorts, paddingInputCode, input]
    · simp [paddingPorts, paddingInputCode]
    · simp [paddingPorts, paddingInputCode]
    · by_cases h : i = j <;> simp [paddingPorts, paddingInputCode, h]
  funext p
  exact congrFun (congrFun hblocks ((paddedChunkIndex r).symm p.1)) ((paddedChunkIndex r).symm p.2)

private def paddedInverseCode (multiply : PowerTwoMultiplicationProvider) (r : ℕ) :
    Code (Fin r × Fin r) (PowerTwoMatrixEntry (Nat.clog 2 r) ⊕ (Fin 2 ⊕ (Fin r × Fin r))) :=
  (powerTwoInverseProgram multiply (Nat.clog 2 r)).toMatrixProgram.inlineOn
    (paddingInputCode r) (paddingRead r)

private theorem paddedInverseCode_work (multiply : PowerTwoMultiplicationProvider) (r : ℕ) :
    (paddedInverseCode multiply r).arithmeticCount =
      (powerTwoInverseProgram multiply (Nat.clog 2 r)).toMatrixProgram.program.arithmeticCount := by
  simp [paddedInverseCode, paddingInputCode_work]

private theorem paddedInverseCode_depth (multiply : PowerTwoMultiplicationProvider) (r : ℕ) :
    (paddedInverseCode multiply r).program.depth ≤
      (powerTwoInverseProgram multiply (Nat.clog 2 r)).toMatrixProgram.program.depth := by
  unfold paddedInverseCode MatrixProgram.inlineOn
  rw [Code.depth_view]
  simpa only [paddingInputCode_depth, Program.depth_renameInputs, Nat.zero_add] using
    (paddingInputCode r).inlineProgram_depth_le
      ((powerTwoInverseProgram multiply (Nat.clog 2 r)).toMatrixProgram.program.renameInputs (paddingRead r))

private def paddedInverseMatrixProgram (multiply : PowerTwoMultiplicationProvider) (r : ℕ) :
    MatrixProgram (Fin r × Fin r) (Fin r) (Fin r) where
  registers := (paddedInverseCode multiply r).length
  program := (paddedInverseCode multiply r).program
  output i j := (paddedInverseCode multiply r).port (.inl
    (Fin.castLE (le_paddedChunkLength r) i, Fin.castLE (le_paddedChunkLength r) j))
  divisionFree := (powerTwoInverseProgram multiply (Nat.clog 2 r)).toMatrixProgram.inlineOn_divisionFree
    (paddingInputCode r) (paddingRead r) (paddingInputCode_divisionFree r)
  workBound := (powerTwoInverseProgram multiply (Nat.clog 2 r)).toMatrixProgram.workBound
  depthBound := (powerTwoInverseProgram multiply (Nat.clog 2 r)).toMatrixProgram.depthBound
  work_le := by
    change (paddedInverseCode multiply r).arithmeticCount ≤ _
    rw [paddedInverseCode_work]
    exact (powerTwoInverseProgram multiply (Nat.clog 2 r)).toMatrixProgram.work_le
  depth_le := (paddedInverseCode_depth multiply r).trans
    (powerTwoInverseProgram multiply (Nat.clog 2 r)).toMatrixProgram.depth_le

private theorem paddedInverseMatrixProgram_evaluate (multiply : PowerTwoMultiplicationProvider)
    (r : ℕ) (M : Matrix (Fin r) (Fin r) ℝ) :
    (paddedInverseMatrixProgram multiply r).evaluate (fun p => M p.1 p.2) = paddedLowerInverse M := by
  let small := powerTwoInverseProgram multiply (Nat.clog 2 r)
  ext i j
  change (small.toMatrixProgram.inlineOn (paddingInputCode r) (paddingRead r)).value
    (fun p => M p.1 p.2) (.inl (Fin.castLE (le_paddedChunkLength r) i,
      Fin.castLE (le_paddedChunkLength r) j)) = paddedLowerInverse M i j
  rw [MatrixProgram.inlineOn_value_output, paddingRead_value, small.realizes,
    paddedLowerInverse, trimChunkMatrix_apply]

/-- The actual inverse provider for any residual matrix width, including a short last chunk. -/
def paddedUnitLowerInverseCircuit (multiply : PowerTwoMultiplicationProvider) (r : ℕ) :
    UnitLowerInverseCircuit r where
  toMatrixProgram := paddedInverseMatrixProgram multiply r
  leftInverse M h := by
    rw [paddedInverseMatrixProgram_evaluate]
    exact (paddedLowerInverse_spec M h).1

theorem paddedUnitLowerInverseCircuit_evaluate (multiply : PowerTwoMultiplicationProvider)
    (r : ℕ) (M : Matrix (Fin r) (Fin r) ℝ) :
    (paddedUnitLowerInverseCircuit multiply r).toMatrixProgram.evaluate (fun p => M p.1 p.2) =
      paddedLowerInverse M := paddedInverseMatrixProgram_evaluate multiply r M

theorem paddedUnitLowerInverseCircuit_arithmeticCount (multiply : PowerTwoMultiplicationProvider) (r : ℕ) :
    (paddedUnitLowerInverseCircuit multiply r).toMatrixProgram.program.arithmeticCount =
      (powerTwoInverseProgram multiply (Nat.clog 2 r)).toMatrixProgram.program.arithmeticCount :=
  paddedInverseCode_work multiply r

theorem paddedUnitLowerInverseCircuit_depth_le (multiply : PowerTwoMultiplicationProvider) (r : ℕ) :
    (paddedUnitLowerInverseCircuit multiply r).toMatrixProgram.program.depth ≤
      (powerTwoInverseProgram multiply (Nat.clog 2 r)).toMatrixProgram.program.depth :=
  paddedInverseCode_depth multiply r

@[simp] theorem paddedUnitLowerInverseCircuit_workBound (multiply : PowerTwoMultiplicationProvider) (r : ℕ) :
    (paddedUnitLowerInverseCircuit multiply r).toMatrixProgram.workBound =
      (powerTwoInverseProgram multiply (Nat.clog 2 r)).toMatrixProgram.workBound := rfl

@[simp] theorem paddedUnitLowerInverseCircuit_depthBound (multiply : PowerTwoMultiplicationProvider) (r : ℕ) :
    (paddedUnitLowerInverseCircuit multiply r).toMatrixProgram.depthBound =
      (powerTwoInverseProgram multiply (Nat.clog 2 r)).toMatrixProgram.depthBound := rfl

end MatrixComplexity.DeltaRule
