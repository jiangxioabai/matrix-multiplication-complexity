import MatrixComplexityLean.DeltaUpperCosts

/-!
# Depth of sequential chunks with parallel preprocessing

Every chunk can prepare its inverse without seeing the incoming state.
Only the applications of the prepared maps belong to the sequential path.
-/

namespace MatrixComplexity.DeltaRule

/-- If every prepared input is ready by depth `prep` and each state
transition and readout adds at most `lag` to the depth of its inputs, the
preparation cost is paid once on each path through the schedule. -/
theorem scheduledDepth_le (stateDepth readoutDepth : ℕ → ℕ) (prep lag : ℕ)
    (hstart : stateDepth 0 ≤ prep)
    (hstate : ∀ i, stateDepth (i + 1) ≤ max prep (stateDepth i) + lag)
    (hreadout : ∀ i, readoutDepth i ≤ max prep (stateDepth i) + lag)
    (steps : ℕ) :
    stateDepth steps ≤ prep + steps * lag ∧
      ∀ i < steps, readoutDepth i ≤ prep + steps * lag := by
  have hprefix (i : ℕ) : stateDepth i ≤ prep + i * lag := by
    induction i with
    | zero => simpa only [Nat.zero_mul, Nat.add_zero] using hstart
    | succ i ih =>
      calc
        _ ≤ max prep (stateDepth i) + lag := hstate i
        _ ≤ (prep + i * lag) + lag :=
          Nat.add_le_add_right (max_le (Nat.le_add_right _ _) ih) _
        _ = _ := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  refine ⟨hprefix steps, fun i hi => ?_⟩
  calc
    _ ≤ max prep (stateDepth i) + lag := hreadout i
    _ ≤ (prep + i * lag) + lag :=
      Nat.add_le_add_right (max_le (Nat.le_add_right _ _) (hprefix i)) _
    _ = prep + (i + 1) * lag := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _

/-- Rounding the chunk count preserves the depth expression in Theorem 4.3.
Here `L` can be the base-two logarithm of the input length. -/
theorem scheduledDepth_le_rounded (N m depth prep lag : ℕ) {L A B : ℝ}
    (hm : 0 < m) (hmN : m ≤ N) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hdepth : depth ≤ prep + chunkCount N m * lag)
    (hprep : (prep : ℝ) ≤ A * L ^ 2) (hlag : (lag : ℝ) ≤ B * L) :
    (depth : ℝ) ≤ A * L ^ 2 + (2 * B) * ((N : ℝ) / m) * L := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hratio : 1 ≤ (N : ℝ) / m :=
    (le_div_iff₀ hm').mpr (by simpa only [one_mul] using (Nat.cast_le.mpr hmN : (m : ℝ) ≤ N))
  have hceil : (chunkCount N m : ℝ) ≤ (N : ℝ) / m + 1 :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hratio)).le
  have hcount : (chunkCount N m : ℝ) ≤ 2 * ((N : ℝ) / m) := by linarith
  have hcast : (depth : ℝ) ≤ (prep : ℝ) + (chunkCount N m : ℝ) * (lag : ℝ) := by
    exact_mod_cast hdepth
  calc
    _ ≤ (prep : ℝ) + (chunkCount N m : ℝ) * (lag : ℝ) := hcast
    _ ≤ A * L ^ 2 + (2 * ((N : ℝ) / m)) * (B * L) :=
      add_le_add hprep (mul_le_mul hcount hlag (Nat.cast_nonneg _) (by positivity))
    _ = _ := by ring

end MatrixComplexity.DeltaRule
