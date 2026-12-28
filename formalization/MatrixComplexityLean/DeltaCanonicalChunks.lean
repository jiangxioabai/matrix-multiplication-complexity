import MatrixComplexityLean.DeltaCanonicalIndex
import MatrixComplexityLean.DeltaChunkSchedule

/-!
# The chunk schedule computes the canonical Delta readouts

The chunk equations and the ordinary finite-index recurrence use the same
input data. The adapter identifies their prefix states for every incoming
state, then transfers the readout and coverage theorems for the scheduled
chunks.
-/

noncomputable section

namespace MatrixComplexity.DeltaRule
open scoped BigOperators

variable {N d m : ℕ}

/-- Every interval fits the requested width, including the final short interval. -/
theorem scheduledChunk_intervalLength_le_width (steps width i : ℕ) :
    Chunk.intervalLength steps width i ≤ width := by
  unfold Chunk.intervalLength Chunk.cut
  by_cases h : steps ≤ width * i
  · have hnext : steps ≤ width * (i + 1) :=
      h.trans (Nat.mul_le_mul_left width (Nat.le_succ i))
    simp [min_eq_left h, min_eq_left hnext]
  · have hstop : min steps (width * (i + 1)) ≤ width * i + width := by
      rw [← Nat.mul_succ]
      exact min_le_right _ _
    rw [min_eq_right (le_of_not_ge h)]
    omega

/-- Collect the scalar coordinates into the matrices read by the chunk algorithm. -/
def chunkOfFinInput (input : FinDeltaCoordinate N d m → ℝ) : Chunk ℝ N (Fin d) (Fin m) where
  keys t i := input (.key t i)
  queries t i := input (.query t i)
  values t c := input (.value t c)
  gate t := input (.gate t)

private def matrixUpdate (input : FinDeltaCoordinate N d m → ℝ) (S : Matrix (Fin d) (Fin m) ℝ)
    (t : Fin N) : Matrix (Fin d) (Fin m) ℝ := finDeltaUpdate input S t

/-- The chunk's prefix state executes exactly the same updates in the same order. -/
theorem chunkOfFinInput_prefixState (input : FinDeltaCoordinate N d m → ℝ)
    (H : Matrix (Fin d) (Fin m) ℝ) (n : ℕ) :
    (chunkOfFinInput input).prefixState H n =
      ((List.finRange N).take n).foldl (finDeltaUpdate input) H := by
  change (chunkOfFinInput input).prefixState H n = ((List.finRange N).take n).foldl (matrixUpdate input) H
  induction n with
  | zero =>
    simpa only [Chunk.prefixState, List.take_zero, List.foldl_nil] using (rfl : H = H)
  | succ n ih =>
    by_cases hn : n < N
    · have hlen : n < (List.finRange N).length := by rw [List.length_finRange]; exact hn
      rw [List.take_succ_eq_append_getElem hlen, List.foldl_append, ← ih]
      have hat : (List.finRange N)[n]'hlen = ⟨n, hn⟩ := by simp
      rw [hat]
      change (chunkOfFinInput input).prefixState H (n + 1) =
        matrixUpdate input ((chunkOfFinInput input).prefixState H n) ⟨n, hn⟩
      rw [Chunk.prefixState.eq_def]
      simp only [dite_eq_left hn]
      funext i c
      simp only [Matrix.add_apply, Chunk.write, Chunk.residualAtState, chunkOfFinInput,
        matrixUpdate, finDeltaUpdate]
      rw [← mul_assoc, mul_comm (input (.key ⟨n, hn⟩ i)) (input (.gate ⟨n, hn⟩))]
    · have hlen : (List.finRange N).length ≤ n := by
        rw [List.length_finRange]
        exact Nat.le_of_not_gt hn
      have hstep : (chunkOfFinInput input).prefixState H (n + 1) =
          (chunkOfFinInput input).prefixState H n := by
        simp only [Chunk.prefixState, dite_eq_right hn]
      rw [hstep, ih, List.take_of_length_le hlen,
        List.take_of_length_le (hlen.trans (Nat.le_succ n))]

/-- A single chunk, with the usual zero initial state, has the canonical readouts. -/
theorem chunkOfFinInput_readouts (input : FinDeltaCoordinate N d m → ℝ) (t : Fin N) (c : Fin m) :
    (chunkOfFinInput input).readouts 0 t c = finDeltaReadoutAt input t c := by
  have hs := chunkOfFinInput_prefixState input (0 : Matrix (Fin d) (Fin m) ℝ) (t.val + 1)
  change (∑ k, input (.query t k) * (chunkOfFinInput input).prefixState 0 (t.val + 1) k c) =
    ∑ k, input (.query t k) * (((List.finRange N).take (t.val + 1)).foldl (finDeltaUpdate input) 0) k c
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun S : Matrix (Fin d) (Fin m) ℝ => input (.query t k) * S k c) hs

/-- A scheduled chunk produces the canonical readout at the corresponding time index. -/
theorem chunkOfFinInput_scheduled_readout (input : FinDeltaCoordinate N d m → ℝ)
    (width i : ℕ) (j : Fin (Chunk.intervalLength N width i)) (c : Fin m) :
    let C := chunkOfFinInput input
    ((C.scheduled width i).evaluate (C.evaluateSchedule width 0 i)).1 j c =
      finDeltaReadoutAt input (Chunk.scheduledIndex (steps := N) width i j) c := by
  dsimp only
  rw [Chunk.scheduled_readouts_correct, chunkOfFinInput_readouts]

/-- The finite schedule computes each original token's readout, including in
a short final chunk. -/
theorem chunkOfFinInput_schedule_computes (input : FinDeltaCoordinate N d m → ℝ)
    {width : ℕ} (hw : 0 < width) (t : Fin N) (c : Fin m) :
    ∃ i < chunkCount N width, ∃ j : Fin (Chunk.intervalLength N width i),
      Chunk.scheduledIndex width i j = t ∧
      let C := chunkOfFinInput input
      ((C.scheduled width i).evaluate (C.evaluateSchedule width 0 i)).1 j c =
        finDeltaReadoutAt input t c := by
  obtain ⟨i, hi, j, hj⟩ := Chunk.exists_scheduledIndex hw t
  refine ⟨i, hi, j, hj, ?_⟩
  simpa only [hj] using chunkOfFinInput_scheduled_readout input width i j c

/-- The final scheduled state also equals the full canonical recurrence. -/
theorem chunkOfFinInput_schedule_terminal (input : FinDeltaCoordinate N d m → ℝ)
    (H : Matrix (Fin d) (Fin m) ℝ) {width : ℕ} (hw : 0 < width) :
    (chunkOfFinInput input).evaluateSchedule width H (chunkCount N width) =
      (List.finRange N).foldl (finDeltaUpdate input) H := by
  have hlen : (List.finRange N).length ≤ N := by simp
  have hs := chunkOfFinInput_prefixState input H N
  rw [List.take_of_length_le hlen] at hs
  exact (Chunk.evaluateSchedule_terminal (chunkOfFinInput input) hw H).trans hs

end MatrixComplexity.DeltaRule
