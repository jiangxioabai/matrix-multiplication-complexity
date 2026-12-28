import MatrixComplexityLean.RectangularRankPowerProgram
import MatrixComplexityLean.DeltaMatrixCircuitProviders

/-!
# Matrix multiplication providers for independent power dimensions

A base decomposition of a three-dimensional multiplication shape supplies a circuit on
any three initial segments of its tuple powers. Inlining this provider preserves the
arithmetic count and dependency depth of the restricted tuple-power program.
-/

noncomputable section

namespace MatrixComplexity.DeltaRule.RectangularRankPowerProgram

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler

variable {u v w rank k m n p : ℕ}

/-- Package the restricted three-size program as a matrix multiplication provider. -/
def restrictThreeCircuit (D : RectangularDecomposition u v w rank)
    (hm : m ≤ u ^ k) (hn : n ≤ v ^ k) (hp : p ≤ w ^ k) :
    MatrixProductCircuit (Fin m) (Fin n) (Fin p) := by
  let c := restrictThree D hm hn hp
  refine {
    toMatrixProgram := {
      registers := c.length
      program := c.program
      output := fun i j => c.port (i, j)
      divisionFree := restrictThree_divisionFree D hm hn hp
      workBound := RankProductProgram.workBound (Fin u) (Fin v) (Fin w) (Fin rank) k
      depthBound := 1 + k * RankProductProgram.stepDepth (Fin u) (Fin v) (Fin w) (Fin rank)
      work_le := ?_
      depth_le := ?_ }
    correct := ?_ }
  · change (restrictThree D hm hn hp).arithmeticCount ≤ _
    rw [restrictThree_arithmeticCount]
    exact RankProductProgram.code_arithmeticCount_le D k
  · change (restrictThree D hm hn hp).program.depth ≤ _
    rw [restrictThree_depth]
    exact RankProductProgram.code_depth_le D k
  · intro A B
    ext i j
    have hLeft : inputLeft (matrixProductInput A B) = A := rfl
    have hRight : inputRight (matrixProductInput A B) = B := rfl
    change (restrictThree D hm hn hp).value (matrixProductInput A B) (i, j) = (A * B) i j
    simpa only [hLeft, hRight] using restrictThree_correct D hm hn hp (matrixProductInput A B) i j

theorem restrictThreeCircuit_arithmeticCount (D : RectangularDecomposition u v w rank)
    (hm : m ≤ u ^ k) (hn : n ≤ v ^ k) (hp : p ≤ w ^ k) :
    (restrictThreeCircuit D hm hn hp).toMatrixProgram.program.arithmeticCount =
      (RankProductProgram.code D k).arithmeticCount := restrictThree_arithmeticCount D hm hn hp

theorem restrictThreeCircuit_depth (D : RectangularDecomposition u v w rank)
    (hm : m ≤ u ^ k) (hn : n ≤ v ^ k) (hp : p ≤ w ^ k) :
    (restrictThreeCircuit D hm hn hp).toMatrixProgram.program.depth =
      (RankProductProgram.code D k).program.depth := restrictThree_depth D hm hn hp

/-- The certified work bound has only linear overhead in the power when the
base rank is at least the dimension of each of the three matrix spaces. -/
theorem restrictThreeCircuit_workBound_le_rank_power (D : RectangularDecomposition u v w rank)
    (hm : m ≤ u ^ k) (hn : n ≤ v ^ k) (hp : p ≤ w ^ k)
    (huv : u * v ≤ rank) (hvw : v * w ≤ rank) (huw : u * w ≤ rank) :
    (restrictThreeCircuit D hm hn hp).toMatrixProgram.workBound ≤
      (1 + 3 * k * (u * v + v * w + u * w)) * rank ^ k := by
  have hLeft : Fintype.card (Fin u × Fin v) ≤ Fintype.card (Fin rank) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using huv
  have hRight : Fintype.card (Fin v × Fin w) ≤ Fintype.card (Fin rank) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using hvw
  have hOutput : Fintype.card (Fin u × Fin w) ≤ Fintype.card (Fin rank) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using huw
  simpa only [restrictThreeCircuit, RankProductProgram.pairCardSum, Fintype.card_prod, Fintype.card_fin] using
    RankProductProgram.workBound_le_rank_power (Fin u) (Fin v) (Fin w) (Fin rank) hLeft hRight hOutput k

end MatrixComplexity.DeltaRule.RectangularRankPowerProgram
