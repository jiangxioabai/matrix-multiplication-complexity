import MatrixComplexityLean.DeltaCanonicalTwoPhaseCircuit
import MatrixComplexityLean.DeltaScheduleDepth

/-!
# Finite work and depth bounds for the compiled Delta circuit

For width equal to the number of channels, the entrywise arithmetic over
all chunks adds at most a quadratic term to the matrix subprogram work.
-/

namespace MatrixComplexity.DeltaRule

open MatrixProductVerification.ReverseCompiler

theorem chunkCount_mul_width_le_twice {N m : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    chunkCount N m * m ≤ 2 * N := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hratio : 1 ≤ (N : ℝ) / m := (le_div_iff₀ hm').mpr (by
    simpa only [one_mul] using (Nat.cast_le.mpr hmN : (m : ℝ) ≤ N))
  have hceil : (chunkCount N m : ℝ) ≤ (N : ℝ) / m + 1 :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hratio)).le
  have hcount : (chunkCount N m : ℝ) ≤ 2 * ((N : ℝ) / m) := by linarith
  have hprod := mul_le_mul_of_nonneg_right hcount hm'.le
  rw [mul_assoc, div_mul_cancel₀ _ hm'.ne'] at hprod
  exact_mod_cast hprod

/-- For the actual stream circuit, the seven matrix product calls per chunk
have a common work bound. Scalar gate overhead totals at most `10 * N^2`. -/
theorem compiledCanonicalDelta_work_le_matrixWork {N m R I : ℕ} (hm : 0 < m) (hmN : m ≤ N)
    (ops : ChunkSubprogramFamily N m N m)
    (hgram : ∀ i, (ops i).gram.program.arithmeticCount ≤ R)
    (hstate : ∀ i, (ops i).stateProduct.program.arithmeticCount ≤ R)
    (hresid : ∀ i, (ops i).residualProduct.program.arithmeticCount ≤ R)
    (hout : ∀ i, (ops i).outgoingProduct.program.arithmeticCount ≤ R)
    (hinv : ∀ i, (ops i).inverse.program.arithmeticCount ≤ I) :
    (compiledCanonicalDelta hm ops).arithmeticCount ≤
      chunkCount N m * (7 * R + I) + 10 * N ^ 2 := by
  let q := chunkCount N m
  have hpre (i) : (ops i).preparationWork ≤ 2 * R + I + N * m := by
    have hG := hgram i
    have hI := hinv i
    have hnm := scheduledChunk_intervalLength_le_width N m i.val
    have hsquare : Chunk.intervalLength N m i.val * Chunk.intervalLength N m i.val ≤ N * m :=
      Nat.mul_le_mul (hnm.trans hmN) hnm
    unfold ChunkSubprograms.preparationWork
    omega
  have hpost (i) : (ops i).applicationWork ≤ 5 * R + 4 * (N * m) := by
    have hS := hstate i
    have hZ := hresid i
    have hY := hout i
    have hnm := scheduledChunk_intervalLength_le_width N m i.val
    have hprod : Chunk.intervalLength N m i.val * m ≤ N * m :=
      Nat.mul_le_mul_right _ (hnm.trans hmN)
    unfold ChunkSubprograms.applicationWork
    omega
  have hround : q * (N * m) ≤ 2 * N ^ 2 := by
    calc
      _ = N * (q * m) := by ring
      _ ≤ N * (2 * N) := Nat.mul_le_mul_left _ (chunkCount_mul_width_le_twice hm hmN)
      _ = _ := by ring
  calc
    _ ≤ q * ((2 * R + I + N * m) + (5 * R + 4 * (N * m))) :=
      compiledCanonicalDelta_arithmeticCount_le hm ops hpre hpost
    _ = q * (7 * R + I) + 5 * (q * (N * m)) := by ring
    _ ≤ _ := by unfold q at *; omega

/-- Shared inverse depth is paid once, while the five state-dependent
products per chunk contribute to the sequential part of the bound. -/
theorem compiledCanonicalDelta_depth_le_matrixDepth {N m L I : ℕ} (hm : 0 < m)
    (ops : ChunkSubprogramFamily N m N m)
    (hgram : ∀ i, (ops i).gram.depthBound ≤ L)
    (hstate : ∀ i, (ops i).stateProduct.depthBound ≤ L)
    (hresid : ∀ i, (ops i).residualProduct.depthBound ≤ L)
    (hout : ∀ i, (ops i).outgoingProduct.depthBound ≤ L)
    (hinv : ∀ i, (ops i).inverse.depthBound ≤ I) :
    (compiledCanonicalDelta hm ops).program.depth ≤
      (2 * L + 1 + I) + chunkCount N m * (5 * L + 4) := by
  apply compiledCanonicalDelta_depth_le hm ops
  · intro i
    have hG := hgram i
    have hI := hinv i
    unfold ChunkSubprograms.preparationDepth
    omega
  · intro i
    have hS := hstate i
    have hZ := hresid i
    have hY := hout i
    unfold ChunkSubprograms.applicationDepth
    omega

end MatrixComplexity.DeltaRule
