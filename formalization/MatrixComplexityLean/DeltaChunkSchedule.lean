import MatrixComplexityLean.DeltaChunkPadding
import MatrixComplexityLean.DeltaUpperCosts

/-!
# The finite chunk algorithm and its chronological schedule

The residual solve, masked output product, and outgoing state product
compute an arbitrary consecutive chunk. A short last chunk uses the
same construction with its actual length.
-/

namespace MatrixComplexity.DeltaRule

open scoped BigOperators Matrix

variable {R D M : Type*} [CommRing R] [Fintype D] {steps : ℕ}

namespace Chunk

/-- The residual block computed using the padded inverse. -/
def solveResiduals (C : Chunk R steps D M) (H : Matrix D M R) : Matrix (Fin steps) M R :=
  paddedLowerInverse C.residualMatrix * (Matrix.diagonal C.gate * (C.values - C.keys * H))

/-- Compute the readouts and outgoing state using the shared residual block. -/
def evaluate (C : Chunk R steps D M) (H : Matrix D M R) :
    Matrix (Fin steps) M R × Matrix D M R :=
  let Z := C.solveResiduals H
  (C.queries * H + inclusiveLower (C.queries * C.keysᵀ) * Z, H + C.keysᵀ * Z)

theorem evaluate_correct (C : Chunk R steps D M) (H : Matrix D M R) :
    C.evaluate H = (C.readouts H, C.prefixState H steps) := by
  unfold evaluate solveResiduals
  rw [← C.residuals_eq_paddedLowerInverse, C.readouts_eq, C.outgoingState_eq]

private def offsetIndex {start count : ℕ} (hfit : start + count ≤ steps)
    (i : Fin count) : Fin steps :=
  ⟨start + i.val, (Nat.add_lt_add_left i.isLt start).trans_le hfit⟩

/-- Restrict all data to a consecutive subinterval. -/
def slice (C : Chunk R steps D M) (start count : ℕ) (hfit : start + count ≤ steps) :
    Chunk R count D M where
  keys i := C.keys (offsetIndex hfit i)
  queries i := C.queries (offsetIndex hfit i)
  values i := C.values (offsetIndex hfit i)
  gate i := C.gate (offsetIndex hfit i)

theorem slice_prefixState (C : Chunk R steps D M) (H : Matrix D M R)
    {start count : ℕ} (hfit : start + count ≤ steps) {n : ℕ} (hn : n ≤ count) :
    (C.slice start count hfit).prefixState (C.prefixState H start) n =
      C.prefixState H (start + n) := by
  induction n with
  | zero => simp [prefixState]
  | succ n ih =>
    have hn' : n < count := by omega
    have hglobal : start + n < steps := (Nat.add_lt_add_left hn' start).trans_le hfit
    rw [show start + (n + 1) = (start + n) + 1 from (Nat.add_assoc start n 1).symm]
    simp only [prefixState, dite_eq_left hn', dite_eq_left hglobal, ih hn'.le]
    rfl

theorem slice_readouts (C : Chunk R steps D M) (H : Matrix D M R)
    {start count : ℕ} (hfit : start + count ≤ steps) (i : Fin count) (j : M) :
    (C.slice start count hfit).readouts (C.prefixState H start) i j =
      C.readouts H (offsetIndex hfit i) j := by
  simp only [readouts]
  rw [C.slice_prefixState H hfit (Nat.succ_le_of_lt i.isLt)]
  have hi : start + i.val.succ = (offsetIndex hfit i).val + 1 := by
    change start + (i.val + 1) = start + i.val + 1
    omega
  change (∑ k, C.queries (offsetIndex hfit i) k * C.prefixState H (start + i.val.succ) k j) = _
  exact congrArg (fun n => ∑ k, C.queries (offsetIndex hfit i) k * C.prefixState H n k j) hi

def cut (steps width i : ℕ) : ℕ := min steps (width * i)

def intervalLength (steps width i : ℕ) : ℕ := cut steps width (i + 1) - cut steps width i

theorem cut_mono_step (steps width i : ℕ) :
    cut steps width i ≤ cut steps width (i + 1) :=
  min_le_min_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem cut_add_intervalLength (steps width i : ℕ) :
    cut steps width i + intervalLength steps width i = cut steps width (i + 1) :=
  Nat.add_sub_of_le (cut_mono_step steps width i)

private theorem interval_fits (steps width i : ℕ) :
    cut steps width i + intervalLength steps width i ≤ steps :=
  (cut_add_intervalLength steps width i).trans_le (min_le_left _ _)

def scheduled (C : Chunk R steps D M) (width i : ℕ) : Chunk R (intervalLength steps width i) D M :=
  C.slice (cut steps width i) (intervalLength steps width i) (interval_fits steps width i)

def scheduledIndex (width i : ℕ) (j : Fin (intervalLength steps width i)) : Fin steps :=
  offsetIndex (interval_fits steps width i) j

/-- Apply the chunk algorithm at consecutive boundaries, serializing only
the outgoing state from one chunk to the next. -/
def evaluateSchedule (C : Chunk R steps D M) (width : ℕ) (H : Matrix D M R) :
    ℕ → Matrix D M R
  | 0 => H
  | i + 1 => ((C.scheduled width i).evaluate (evaluateSchedule C width H i)).2

theorem evaluateSchedule_correct (C : Chunk R steps D M) (width : ℕ) (H : Matrix D M R)
    (i : ℕ) : C.evaluateSchedule width H i = C.prefixState H (cut steps width i) := by
  induction i with
  | zero => simp [evaluateSchedule, cut, prefixState]
  | succ i ih =>
    rw [evaluateSchedule, ih, evaluate_correct]
    change (C.scheduled width i).prefixState (C.prefixState H (cut steps width i))
      (intervalLength steps width i) = _
    rw [scheduled, C.slice_prefixState H (interval_fits steps width i) le_rfl,
      cut_add_intervalLength]

theorem scheduled_readouts_correct (C : Chunk R steps D M) (width : ℕ) (H : Matrix D M R)
    (i : ℕ) (t : Fin (intervalLength steps width i)) (j : M) :
    ((C.scheduled width i).evaluate (C.evaluateSchedule width H i)).1 t j =
      C.readouts H (scheduledIndex width i t) j := by
  rw [C.evaluateSchedule_correct, evaluate_correct]
  exact C.slice_readouts H (interval_fits steps width i) t j

theorem cut_at_chunkCount (steps width : ℕ) (hw : 0 < width) :
    cut steps width (chunkCount steps width) = steps := by
  have h := Nat.le_ceil ((steps : ℝ) / (width : ℝ))
  have hb : (steps : ℝ) ≤ (chunkCount steps width : ℝ) * (width : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr hw)).mp h
  have hNat : steps ≤ width * chunkCount steps width := by
    rw [mul_comm]
    exact_mod_cast hb
  exact min_eq_left hNat

/-- Quotient and remainder locate every time index in the finite schedule.
The final interval may be shorter than the requested width. -/
theorem exists_scheduledIndex {width : ℕ} (hw : 0 < width) (t : Fin steps) :
    ∃ i < chunkCount steps width,
      ∃ j : Fin (intervalLength steps width i), scheduledIndex width i j = t := by
  let i := t.val / width
  let rem := t.val % width
  have hsplit : rem + width * i = t.val := Nat.mod_add_div _ _
  have hrem : rem < width := Nat.mod_lt _ hw
  have hleft : width * i ≤ t.val := by omega
  have hstart : cut steps width i = width * i := min_eq_right (hleft.trans t.isLt.le)
  have hright : t.val < width * (i + 1) := by rw [Nat.mul_succ]; omega
  have hstop : t.val < cut steps width (i + 1) := lt_min t.isLt hright
  have hi : i < chunkCount steps width := by
    by_contra! hbad
    have hcmp : cut steps width (chunkCount steps width) ≤ cut steps width i :=
      min_le_min_left _ (Nat.mul_le_mul_left _ hbad)
    rw [cut_at_chunkCount steps width hw, hstart] at hcmp
    exact (not_lt_of_ge (hcmp.trans hleft)) t.isLt
  have hj : rem < intervalLength steps width i := by
    have hlen := cut_add_intervalLength steps width i
    omega
  refine ⟨i, hi, ⟨rem, hj⟩, Fin.ext ?_⟩
  change cut steps width i + rem = t.val
  omega

/-- The ceiling number of chunks reaches the exact terminal state. -/
theorem evaluateSchedule_terminal (C : Chunk R steps D M) {width : ℕ} (hw : 0 < width)
    (H : Matrix D M R) :
    C.evaluateSchedule width H (chunkCount steps width) = C.prefixState H steps := by
  rw [C.evaluateSchedule_correct, cut_at_chunkCount steps width hw]

end Chunk
end MatrixComplexity.DeltaRule
