import MatrixComplexityLean.DeltaCanonicalTwoPhaseCircuit
import MatrixComplexityLean.DeltaPaddedTriangularCircuit
import MatrixComplexityLean.DeltaRankSymmetry
import MatrixComplexityLean.RectangularPowerRestriction

/-!
# Rank-power providers for the Delta chunk circuit

The base shape `(s, p, s)` and its two cyclic rotations cover the four
multiplication shapes in Table 2. The inverse provider uses identity padding
to handle the shorter last chunk as well as full-width chunks.
-/

noncomputable section

namespace MatrixComplexity.DeltaRule

open RectangularRankPowerProgram

variable {s p rank k n d m : ℕ}

/-- Supply every matrix operation for one length-`n` chunk. The provider types
certify each product and the left inverse of each unit lower triangular input. -/
def chunkRankSubprograms (basis : Decomposition s p rank)
    (multiply : PowerTwoMultiplicationProvider) (hnm : n ≤ m) (hmd : m ≤ d)
    (hms : m ≤ s ^ k) (hdp : d ≤ p ^ k) : ChunkSubprograms n d m where
  gram := restrictThreeCircuit basis (hnm.trans hms) hdp (hnm.trans hms)
  inverse := paddedUnitLowerInverseCircuit multiply n
  stateProduct := restrictThreeCircuit basis (hnm.trans hms) hdp hms
  residualProduct := restrictThreeCircuit
    (rotateRectangularCoefficients (rotateRectangularCoefficients basis))
    (hnm.trans hms) (hnm.trans hms) (hmd.trans hdp)
  outgoingProduct := restrictThreeCircuit (rotateRectangularCoefficients basis)
    hdp (hnm.trans hms) hms

theorem chunkRankSubprograms_preparationWork_le (basis : Decomposition s p rank)
    (multiply : PowerTwoMultiplicationProvider) (hnm : n ≤ m) (hmd : m ≤ d)
    (hms : m ≤ s ^ k) (hdp : d ≤ p ^ k) :
    (chunkRankSubprograms basis multiply hnm hmd hms hdp).preparationWork ≤
      2 * RankProductProgram.workBound (Fin s) (Fin p) (Fin s) (Fin rank) k + n * n +
        (powerTwoInverseProgram multiply (Nat.clog 2 n)).toMatrixProgram.workBound := by
  let ops := chunkRankSubprograms basis multiply hnm hmd hms hdp
  have hGram := ops.gram.toMatrixProgram.work_le
  have hInverse := ops.inverse.toMatrixProgram.work_le
  exact Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hGram) (n * n)) hInverse

theorem chunkRankSubprograms_applicationWork_le (basis : Decomposition s p rank)
    (multiply : PowerTwoMultiplicationProvider) (hnm : n ≤ m) (hmd : m ≤ d)
    (hms : m ≤ s ^ k) (hdp : d ≤ p ^ k) :
    (chunkRankSubprograms basis multiply hnm hmd hms hdp).applicationWork ≤
      2 * RankProductProgram.workBound (Fin s) (Fin p) (Fin s) (Fin rank) k +
        2 * RankProductProgram.workBound (Fin s) (Fin s) (Fin p) (Fin rank) k +
        RankProductProgram.workBound (Fin p) (Fin s) (Fin s) (Fin rank) k + 3 * (n * m) + d * m := by
  let ops := chunkRankSubprograms basis multiply hnm hmd hms hdp
  have hState := Nat.mul_le_mul_left 2 ops.stateProduct.toMatrixProgram.work_le
  have hResidual := Nat.mul_le_mul_left 2 ops.residualProduct.toMatrixProgram.work_le
  have hProducts := Nat.add_le_add (Nat.add_le_add hState hResidual)
    ops.outgoingProduct.toMatrixProgram.work_le
  exact Nat.add_le_add_right (Nat.add_le_add_right hProducts (3 * (n * m))) (d * m)

/-- A single rank-power work estimate bounds all three orientations in the
chunk. The inverse remains accounted for by its own certified work bound. -/
theorem chunkRankSubprograms_work_le_rank_power (basis : Decomposition s p rank)
    (multiply : PowerTwoMultiplicationProvider) (hnm : n ≤ m) (hmd : m ≤ d)
    (hms : m ≤ s ^ k) (hdp : d ≤ p ^ k) (hsp : s * p ≤ rank) (hss : s * s ≤ rank) :
    let W := (1 + 3 * k * (s * p + p * s + s * s)) * rank ^ k
    let ops := chunkRankSubprograms basis multiply hnm hmd hms hdp
    ops.preparationWork ≤ 2 * W + n * n + ops.inverse.toMatrixProgram.workBound ∧
      ops.applicationWork ≤ 5 * W + 3 * (n * m) + d * m := by
  let W := (1 + 3 * k * (s * p + p * s + s * s)) * rank ^ k
  let ops := chunkRankSubprograms basis multiply hnm hmd hms hdp
  change ops.preparationWork ≤ 2 * W + n * n + ops.inverse.toMatrixProgram.workBound ∧
    ops.applicationWork ≤ 5 * W + 3 * (n * m) + d * m
  have hps : p * s ≤ rank := by simpa only [Nat.mul_comm p s] using hsp
  have hns := hnm.trans hms
  have hBase : RankProductProgram.workBound (Fin s) (Fin p) (Fin s) (Fin rank) k ≤ W :=
    restrictThreeCircuit_workBound_le_rank_power basis hns hdp hns hsp hps hss
  have hResidual : RankProductProgram.workBound (Fin s) (Fin s) (Fin p) (Fin rank) k ≤ W := by
    have h := restrictThreeCircuit_workBound_le_rank_power
      (rotateRectangularCoefficients (rotateRectangularCoefficients basis))
      hns hns (hmd.trans hdp) hss hsp hsp
    change RankProductProgram.workBound (Fin s) (Fin s) (Fin p) (Fin rank) k ≤ _ at h
    have hpairs : s * s + s * p + s * p = s * p + p * s + s * s := by
      rw [Nat.mul_comm p s]
      omega
    simpa only [hpairs, W] using h
  have hOut : RankProductProgram.workBound (Fin p) (Fin s) (Fin s) (Fin rank) k ≤ W := by
    have h := restrictThreeCircuit_workBound_le_rank_power (rotateRectangularCoefficients basis)
      hdp hns hms hps hss hps
    change RankProductProgram.workBound (Fin p) (Fin s) (Fin s) (Fin rank) k ≤ _ at h
    have hpairs : p * s + s * s + p * s = s * p + p * s + s * s := by
      rw [Nat.mul_comm p s]
      omega
    simpa only [hpairs, W] using h
  have hPre := chunkRankSubprograms_preparationWork_le basis multiply hnm hmd hms hdp
  have hPost := chunkRankSubprograms_applicationWork_le basis multiply hnm hmd hms hdp
  change ops.preparationWork ≤
    2 * RankProductProgram.workBound (Fin s) (Fin p) (Fin s) (Fin rank) k + n * n +
      ops.inverse.toMatrixProgram.workBound at hPre
  change ops.applicationWork ≤ _ at hPost
  exact ⟨by omega, by omega⟩

theorem chunkRankSubprograms_preparationDepth (basis : Decomposition s p rank)
    (multiply : PowerTwoMultiplicationProvider) (hnm : n ≤ m) (hmd : m ≤ d)
    (hms : m ≤ s ^ k) (hdp : d ≤ p ^ k) :
    (chunkRankSubprograms basis multiply hnm hmd hms hdp).preparationDepth =
      2 * (1 + k * RankProductProgram.stepDepth (Fin s) (Fin p) (Fin s) (Fin rank)) + 1 +
        (powerTwoInverseProgram multiply (Nat.clog 2 n)).toMatrixProgram.depthBound := rfl

theorem chunkRankSubprograms_applicationDepth (basis : Decomposition s p rank)
    (multiply : PowerTwoMultiplicationProvider) (hnm : n ≤ m) (hmd : m ≤ d)
    (hms : m ≤ s ^ k) (hdp : d ≤ p ^ k) :
    (chunkRankSubprograms basis multiply hnm hmd hms hdp).applicationDepth =
      2 * (1 + k * RankProductProgram.stepDepth (Fin s) (Fin p) (Fin s) (Fin rank)) +
        2 * (1 + k * RankProductProgram.stepDepth (Fin s) (Fin s) (Fin p) (Fin rank)) +
        (1 + k * RankProductProgram.stepDepth (Fin p) (Fin s) (Fin s) (Fin rank)) + 4 := rfl

/-- Compile the same rank basis for every interval in the canonical schedule. -/
def chunkRankSubprogramFamily {N width : ℕ} (basis : Decomposition s p rank)
    (multiply : PowerTwoMultiplicationProvider) (hwm : width ≤ m) (hmd : m ≤ d)
    (hms : m ≤ s ^ k) (hdp : d ≤ p ^ k) : ChunkSubprogramFamily N width d m :=
  fun i => chunkRankSubprograms basis multiply
    ((scheduledChunk_intervalLength_le_width N width i.val).trans hwm) hmd hms hdp

end MatrixComplexity.DeltaRule
