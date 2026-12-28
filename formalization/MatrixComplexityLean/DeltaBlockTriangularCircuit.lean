import MatrixComplexityLean.ArithmeticInputCode
import MatrixComplexityLean.DeltaMatrixCircuitProviders

/-!
# A division-free program for recursive triangular inversion

The two diagonal inverse calls read the original input wires. Two half-size
matrix products and an entrywise subtraction form the lower-left block.
The remaining output entries are aliases for existing wires.
-/

noncomputable section

namespace MatrixComplexity.DeltaRule

open ArithmeticInputCode MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler

abbrev PowerTwoMatrixEntry (k : ℕ) := Fin (2 ^ k) × Fin (2 ^ k)

/-- A square matrix multiplication program at every power-of-two size. -/
abbrev PowerTwoMultiplicationProvider :=
  (k : ℕ) → MatrixProductCircuit (Fin (2 ^ k)) (Fin (2 ^ k)) (Fin (2 ^ k))

/-- A program realizing the recursive formula on all input matrices. -/
structure PowerTwoInverseProgram (k : ℕ)
    extends MatrixProgram (PowerTwoMatrixEntry k) (Fin (2 ^ k)) (Fin (2 ^ k)) where
  realizes (M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ) :
    toMatrixProgram.evaluate (fun p => M p.1 p.2) = powerTwoLowerInverse k M

private def inverseBase : PowerTwoInverseProgram 0 := by
  let code := (inputCode (PowerTwoMatrixEntry 0)).constantWire 1
  refine {
    toMatrixProgram := {
      registers := code.length
      program := code.program
      output := fun _ _ => code.port none
      divisionFree := ?_
      workBound := 0
      depthBound := 0
      work_le := ?_
      depth_le := ?_ }
    realizes := ?_ }
  · change code.DivisionFree
    simp [code]
  · change code.arithmeticCount ≤ 0
    simp [code, Code.constantWire, Gate.arithmeticCost]
  · change code.program.depth ≤ 0
    simp [code, Code.constantWire, Gate.wireDepth, Gate.runWith]
  · intro M
    ext i j
    change code.value (fun p => M p.1 p.2) none = (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℝ) i j
    have h : i = j := by
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      simp only [pow_zero] at hi hj
      omega
    subst j
    simp [code]

private def blockEntry (k : ℕ)
    (row col : Fin (2 ^ k) → Fin (2 ^ k) ⊕ Fin (2 ^ k))
    (p : PowerTwoMatrixEntry k) : PowerTwoMatrixEntry (k + 1) :=
  (powerTwoHalves k (row p.1), powerTwoHalves k (col p.2))

private def inverseStep (k : ℕ) (small : PowerTwoInverseProgram k)
    (multiply : MatrixProductCircuit (Fin (2 ^ k)) (Fin (2 ^ k)) (Fin (2 ^ k))) :
    PowerTwoInverseProgram (k + 1) := by
  let Side := Fin (2 ^ k)
  let Entry := PowerTwoMatrixEntry k
  let Input := PowerTwoMatrixEntry (k + 1)
  let RightPorts := Entry ⊕ (Entry ⊕ Input)
  let FirstPorts := Entry ⊕ RightPorts
  let SecondPorts := Entry ⊕ FirstPorts
  let source := inputCode Input
  let leftRead : Entry → Input := blockEntry k Sum.inl Sum.inl
  let leftCode := small.toMatrixProgram.inlineOn source leftRead
  let rightRead : Entry → Entry ⊕ Input := fun p => .inr (blockEntry k Sum.inr Sum.inr p)
  let rightCode := small.toMatrixProgram.inlineOn leftCode rightRead
  let firstLeft : Matrix Side Side RightPorts := fun i j => .inl (i, j)
  let firstRight : Matrix Side Side RightPorts :=
    fun i j => .inr (.inr (blockEntry k Sum.inr Sum.inl (i, j)))
  let firstCode := multiply.toMatrixProgram.inlineOn rightCode (matrixProductInput firstLeft firstRight)
  let secondLeft : Matrix Side Side FirstPorts := fun i j => .inl (i, j)
  let secondRight : Matrix Side Side FirstPorts := fun i j => .inr (.inr (.inl (i, j)))
  let secondCode := multiply.toMatrixProgram.inlineOn firstCode (matrixProductInput secondLeft secondRight)
  let withZero := secondCode.constantWire 0
  let zeros : Matrix Side Side (Option SecondPorts) := fun _ _ => none
  let productEntries : Matrix Side Side (Option SecondPorts) := fun i j => some (.inl (i, j))
  let negativeCode := zipMatrices EntryOp.sub withZero zeros productEntries
  let outputBlocks : Matrix (Side ⊕ Side) (Side ⊕ Side) (Entry ⊕ Option SecondPorts) :=
    Matrix.fromBlocks
      (fun i j => .inr (some (.inr (.inr (.inr (.inl (i, j)))))))
      (fun _ _ => .inr none)
      (fun i j => .inl (i, j))
      (fun i j => .inr (some (.inr (.inr (.inl (i, j))))))
  let d := small.toMatrixProgram.depthBound
  let m := multiply.toMatrixProgram.depthBound
  refine {
    toMatrixProgram := {
      registers := negativeCode.length
      program := negativeCode.program
      output := fun i j => negativeCode.port
        (outputBlocks ((powerTwoHalves k).symm i) ((powerTwoHalves k).symm j))
      divisionFree := ?_
      workBound := 2 * small.toMatrixProgram.workBound + 2 * multiply.toMatrixProgram.workBound +
        (2 ^ k) * (2 ^ k)
      depthBound := d + m + m + 1
      work_le := ?_
      depth_le := ?_ }
    realizes := ?_ }
  · change negativeCode.DivisionFree
    have hsource : source.DivisionFree := inputCode_divisionFree
    have hl : leftCode.DivisionFree := small.toMatrixProgram.inlineOn_divisionFree _ _ hsource
    have hr : rightCode.DivisionFree := small.toMatrixProgram.inlineOn_divisionFree _ _ hl
    have hfirst : firstCode.DivisionFree := multiply.toMatrixProgram.inlineOn_divisionFree _ _ hr
    have hsecond : secondCode.DivisionFree := multiply.toMatrixProgram.inlineOn_divisionFree _ _ hfirst
    have hz : withZero.DivisionFree := (Code.divisionFree_constantWire secondCode 0).mpr hsecond
    exact zipMatrices_divisionFree _ _ _ _ hz
  · change negativeCode.arithmeticCount ≤ _
    simp only [negativeCode, zipMatrices_work, withZero, Code.constantWire, Code.arithmeticCount_append,
      Gate.arithmeticCost, Nat.add_zero, secondCode, firstCode, rightCode, leftCode,
      MatrixProgram.inlineOn_arithmeticCount, source, inputCode_arithmeticCount,
      Nat.zero_add, Side, Entry, PowerTwoMatrixEntry, Fintype.card_prod, Fintype.card_fin]
    have hinverse := small.toMatrixProgram.work_le
    have hmul := multiply.toMatrixProgram.work_le
    omega
  · change negativeCode.program.depth ≤ d + m + m + 1
    have hlRead : ∀ p, source.portDepth (leftRead p) ≤ 0 := by
      intro p
      simp [source]
    have hl : leftCode.program.depth ≤ d := by
      simpa [d, source] using small.toMatrixProgram.inlineOn_depth_le source leftRead 0 hlRead
    have hrRead : ∀ p, leftCode.portDepth (rightRead p) ≤ 0 := by
      intro p
      exact (small.toMatrixProgram.inlineOn_portDepth_outer source leftRead _).le.trans (by simp [source])
    have hr : rightCode.program.depth ≤ d :=
      (small.toMatrixProgram.inlineOn_depth_le leftCode rightRead 0 hrRead).trans
        (max_le hl (by simp [d]))
    have hfirst : firstCode.program.depth ≤ d + m :=
      (multiply.toMatrixProgram.inlineOn_depth_le rightCode (matrixProductInput firstLeft firstRight) d
        (fun _ => (rightCode.portDepth_le_depth _).trans hr)).trans
          (max_le (hr.trans (Nat.le_add_right _ _)) le_rfl)
    have hsecond : secondCode.program.depth ≤ d + m + m :=
      (multiply.toMatrixProgram.inlineOn_depth_le firstCode (matrixProductInput secondLeft secondRight) (d + m)
        (fun _ => (firstCode.portDepth_le_depth _).trans hfirst)).trans
          (max_le (hfirst.trans (Nat.le_add_right _ _)) le_rfl)
    have hz : withZero.program.depth ≤ d + m + m := by
      simpa [withZero, Code.constantWire, Gate.wireDepth, Gate.runWith] using hsecond
    exact (zipMatrices_program_depth_le EntryOp.sub withZero zeros productEntries (d + m + m)
      (fun _ _ => (withZero.portDepth_le_depth _).trans hz)
      (fun _ _ => (withZero.portDepth_le_depth _).trans hz)).trans
        (max_le (hz.trans (Nat.le_succ _)) le_rfl)
  · intro M
    let input : Input → ℝ := fun p => M p.1 p.2
    let B := splitPowerTwoMatrix k M
    let Ainv := powerTwoLowerInverse k B.toBlocks₁₁
    let Cinv := powerTwoLowerInverse k B.toBlocks₂₂
    let G := B.toBlocks₂₁
    have hsource (p : Input) : source.value input p = input p :=
      inputCode_value input p
    have hLeftInput : source.value input ∘ leftRead = fun p : Entry => B.toBlocks₁₁ p.1 p.2 := by
      funext p
      exact hsource _
    have hLeft (i j : Side) : leftCode.value input (.inl (i, j)) = Ainv i j := by
      change (small.toMatrixProgram.inlineOn source leftRead).value input (.inl (i, j)) = _
      rw [MatrixProgram.inlineOn_value_output, hLeftInput, small.realizes]
    have hRightInput : leftCode.value input ∘ rightRead = fun p : Entry => B.toBlocks₂₂ p.1 p.2 := by
      funext p
      exact (small.toMatrixProgram.inlineOn_value_outer source leftRead input _).trans (hsource _)
    have hRight (i j : Side) : rightCode.value input (.inl (i, j)) = Cinv i j := by
      change (small.toMatrixProgram.inlineOn leftCode rightRead).value input (.inl (i, j)) = _
      rw [MatrixProgram.inlineOn_value_output, hRightInput, small.realizes]
    have hFirstLeft : evalMatrix rightCode input firstLeft = Cinv := by
      ext i j
      exact hRight i j
    have hFirstRight : evalMatrix rightCode input firstRight = G := by
      ext i j
      exact (small.toMatrixProgram.inlineOn_value_outer leftCode rightRead input
        (.inr (blockEntry k Sum.inr Sum.inl (i,j)))).trans
        ((small.toMatrixProgram.inlineOn_value_outer source leftRead input _).trans (hsource _))
    have hFirst (i j : Side) : firstCode.value input (.inl (i, j)) = (Cinv * G) i j := by
      simpa only [firstCode, hFirstLeft, hFirstRight] using
        multiply.inlineOn_mul rightCode firstLeft firstRight input i j
    have hSecondLeft : evalMatrix firstCode input secondLeft = Cinv * G := by
      ext i j
      exact hFirst i j
    have hSecondRight : evalMatrix firstCode input secondRight = Ainv := by
      ext i j
      exact (multiply.toMatrixProgram.inlineOn_value_outer rightCode
        (matrixProductInput firstLeft firstRight) input (.inr (.inl (i,j)))).trans
        ((small.toMatrixProgram.inlineOn_value_outer leftCode rightRead input _).trans (hLeft i j))
    have hSecond (i j : Side) : secondCode.value input (.inl (i, j)) = (Cinv * G * Ainv) i j := by
      simpa only [secondCode, hSecondLeft, hSecondRight] using
        multiply.inlineOn_mul firstCode secondLeft secondRight input i j
    have hblocks : (fun i j => negativeCode.value input (outputBlocks i j)) =
        Matrix.fromBlocks Ainv 0 (-(Cinv * G * Ainv)) Cinv := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · change negativeCode.value input (.inr (some (.inr (.inr (.inr (.inl (i,j))))))) = Ainv i j
        simp only [negativeCode, zipMatrices_value_outer,
          withZero, Code.value_constantWire_old, secondCode, firstCode, rightCode,
          MatrixProgram.inlineOn_value_outer, hLeft]
      · change negativeCode.value input (.inr none) = 0
        simp only [negativeCode, zipMatrices_value_outer,
          withZero, Code.value_constantWire_new, Matrix.zero_apply]
      · change negativeCode.value input (.inl (i,j)) = -(Cinv * G * Ainv) i j
        refine (zipMatrices_value_entry EntryOp.sub withZero zeros productEntries input i j).trans ?_
        simp only [
          withZero, zeros, productEntries, Code.value_constantWire_new, Code.value_constantWire_old,
          hSecond, EntryOp.evaluate, zero_sub, Matrix.neg_apply]
      · change negativeCode.value input (.inr (some (.inr (.inr (.inl (i,j)))))) = Cinv i j
        simp only [negativeCode, zipMatrices_value_outer,
          withZero, Code.value_constantWire_old, secondCode, firstCode, MatrixProgram.inlineOn_value_outer,
          hRight]
    exact congrArg (Matrix.reindex (powerTwoHalves k) (powerTwoHalves k)) hblocks

/-- The recursive program and its exact matrix formula. -/
def powerTwoInverseProgram (multiply : PowerTwoMultiplicationProvider) : (k : ℕ) → PowerTwoInverseProgram k
  | 0 => inverseBase
  | k + 1 => inverseStep k (powerTwoInverseProgram multiply k) (multiply k)

@[simp] theorem powerTwoInverseProgram_work_zero (multiply : PowerTwoMultiplicationProvider) :
    (powerTwoInverseProgram multiply 0).toMatrixProgram.workBound = 0 := rfl

@[simp] theorem powerTwoInverseProgram_depth_zero (multiply : PowerTwoMultiplicationProvider) :
    (powerTwoInverseProgram multiply 0).toMatrixProgram.depthBound = 0 := rfl

theorem powerTwoInverseProgram_work_succ (multiply : PowerTwoMultiplicationProvider) (k : ℕ) :
    (powerTwoInverseProgram multiply (k + 1)).toMatrixProgram.workBound =
      2 * (powerTwoInverseProgram multiply k).toMatrixProgram.workBound +
        2 * (multiply k).toMatrixProgram.workBound + (2 ^ k) * (2 ^ k) := rfl

theorem powerTwoInverseProgram_depth_succ (multiply : PowerTwoMultiplicationProvider) (k : ℕ) :
    (powerTwoInverseProgram multiply (k + 1)).toMatrixProgram.depthBound =
      (powerTwoInverseProgram multiply k).toMatrixProgram.depthBound +
        (multiply k).toMatrixProgram.depthBound + (multiply k).toMatrixProgram.depthBound + 1 := rfl

/-- The inverse provider consumed by the Delta chunk compiler. -/
def powerTwoUnitLowerInverseCircuit (multiply : PowerTwoMultiplicationProvider) (k : ℕ) :
    UnitLowerInverseCircuit (2 ^ k) where
  toMatrixProgram := (powerTwoInverseProgram multiply k).toMatrixProgram
  leftInverse M h := by
    rw [(powerTwoInverseProgram multiply k).realizes]
    exact (powerTwoLowerInverse_spec k M h).1

end MatrixComplexity.DeltaRule
