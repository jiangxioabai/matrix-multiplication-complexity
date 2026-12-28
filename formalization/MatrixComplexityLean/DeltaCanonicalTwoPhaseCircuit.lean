import MatrixComplexityLean.DeltaCanonicalScheduleCircuit
import MatrixComplexityLean.DeltaChunkCircuit
import MatrixComplexityLean.ArithmeticInputCode
import Mathlib.Data.Fintype.Sigma

/-!
# A two-phase Delta circuit from matrix subprograms

One independent precomputation per chunk produces the inverse and masked
query-key product. The state-dependent programs read these prepared wires
and keep the earlier readout registers available through the whole stream.
-/

noncomputable section

namespace MatrixComplexity.DeltaRule

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
open MatrixComplexity.ArithmeticInputCode
open scoped Matrix

private def coordinateEquiv (N d m : ℕ) : FinDeltaCoordinate N d m ≃
    ((Fin N × Fin d) ⊕ (Fin N × Fin d)) ⊕ ((Fin N × Fin m) ⊕ Fin N) where
  toFun
    | .key t i => .inl (.inl (t, i))
    | .query t i => .inl (.inr (t, i))
    | .value t c => .inr (.inl (t, c))
    | .gate t => .inr (.inr t)
  invFun
    | .inl (.inl (t, i)) => .key t i
    | .inl (.inr (t, i)) => .query t i
    | .inr (.inl (t, c)) => .value t c
    | .inr (.inr t) => .gate t
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (⟨t, i⟩ | ⟨t, i⟩) | (⟨t, c⟩ | t) <;> rfl

local instance (N d m : ℕ) : Fintype (FinDeltaCoordinate N d m) :=
  Fintype.ofEquiv _ (coordinateEquiv N d m).symm

/-- Matrix subprograms used by one chunk of its actual length. -/
structure ChunkSubprograms (n d m : ℕ) where
  gram : MatrixProductCircuit (Fin n) (Fin d) (Fin n)
  inverse : UnitLowerInverseCircuit n
  stateProduct : MatrixProductCircuit (Fin n) (Fin d) (Fin m)
  residualProduct : MatrixProductCircuit (Fin n) (Fin n) (Fin m)
  outgoingProduct : MatrixProductCircuit (Fin d) (Fin n) (Fin m)

abbrev ChunkSubprogramFamily (N width d m : ℕ) :=
  ∀ i : Fin (chunkCount N width), ChunkSubprograms (Chunk.intervalLength N width i.val) d m

abbrev PreparedChunkPort (N width : ℕ) :=
  Σ i : Fin (chunkCount N width), ChunkCircuit.PreparedIndex (Chunk.intervalLength N width i.val)

variable {N d m width : ℕ} {X P : Type*}

private def canonicalDataPorts (width i : ℕ) (read : FinDeltaCoordinate N d m → P) :
    ChunkCircuit.DataPorts (Chunk.intervalLength N width i) (Fin d) (Fin m) P where
  keys t j := read (.key (Chunk.scheduledIndex width i t) j)
  queries t j := read (.query (Chunk.scheduledIndex width i t) j)
  values t j := read (.value (Chunk.scheduledIndex width i t) j)
  gate t := read (.gate (Chunk.scheduledIndex width i t))

private theorem canonicalDataPorts_evaluate (width i : ℕ) (read : FinDeltaCoordinate N d m → P)
    (code : Code X P) (values : X → ℝ) (input : FinDeltaCoordinate N d m → ℝ)
    (h : ∀ x, code.value values (read x) = input x) :
    (canonicalDataPorts width i read).evaluate code values = (chunkOfFinInput input).scheduled width i := by
  have hfun : (fun x => code.value values (read x)) = input := funext h
  change (chunkOfFinInput (fun x => code.value values (read x))).scheduled width i = _
  rw [hfun]

private def zeroOutputCode (X P : Type*) : Code X P :=
  (Code.ofProgram ((Program.empty (X := X)).push (.constant 0))).view (fun _ => 0)

private def preBlock (subprograms : ChunkSubprogramFamily N width d m) (i : ℕ) :
    Code (FinDeltaCoordinate N d m ⊕ Empty) (ChunkCircuit.PreparedIndex (Chunk.intervalLength N width i)) :=
  if hi : i < chunkCount N width then
    let ops := subprograms ⟨i, hi⟩
    (ChunkCircuit.precompute ops.gram ops.inverse (inputCode (FinDeltaCoordinate N d m ⊕ Empty))
      (canonicalDataPorts width i Sum.inl)).view Sum.inl
  else zeroOutputCode _ _

private def preStep (subprograms : ChunkSubprogramFamily N width d m) (i : ℕ) :
    ScheduleStep (FinDeltaCoordinate N d m) Empty (PreparedChunkPort N width) where
  length := (preBlock subprograms i).length
  program := (preBlock subprograms i).program
  nextState := Empty.elim
  output p := if hp : p.1.val = i then
    let p' : ChunkCircuit.PreparedIndex (Chunk.intervalLength N width i) :=
      congrArg (Chunk.intervalLength N width) hp ▸ p.2
    some ((preBlock subprograms i).port p')
    else none

/-- All raw wires and the independent preparations for the complete schedule. -/
def preparedChunkCode (subprograms : ChunkSubprogramFamily N width d m) :
    Code (FinDeltaCoordinate N d m) (FinDeltaCoordinate N d m ⊕ PreparedChunkPort N width) :=
  prepareSchedule (inputCode (FinDeltaCoordinate N d m)) (preStep subprograms) (chunkCount N width)

@[simp] theorem preparedChunkCode_raw_value (subprograms : ChunkSubprogramFamily N width d m)
    (input : FinDeltaCoordinate N d m → ℝ) (x : FinDeltaCoordinate N d m) :
    (preparedChunkCode subprograms).value input (.inl x) = input x := by
  simp [preparedChunkCode]

private theorem preparedChunkCode_prepared_value (subprograms : ChunkSubprogramFamily N width d m)
    (i : Fin (chunkCount N width)) (p : ChunkCircuit.PreparedIndex (Chunk.intervalLength N width i.val))
    (input : FinDeltaCoordinate N d m → ℝ) :
    (preparedChunkCode subprograms).value input (.inr ⟨i, p⟩) =
      (preBlock subprograms i.val).value (Sum.elim input Empty.elim) p := by
  have hraw : (inputCode (FinDeltaCoordinate N d m)).value input = input :=
    funext (inputCode_value input)
  unfold preparedChunkCode
  rw [prepareSchedule_value_of_written (inputCode (FinDeltaCoordinate N d m))
    (preStep subprograms) i.isLt input ⟨i, p⟩ ((preBlock subprograms i.val).port p)]
  · rw [hraw]
    rfl
  · simp [preStep]
  · intro j hj _
    simp [preStep, show i.val ≠ j from ne_of_lt hj]

private abbrev PostInput (N width d m : ℕ) :=
  (FinDeltaCoordinate N d m ⊕ PreparedChunkPort N width) ⊕ StatePort d m

private def postPreparedPorts (i : Fin (chunkCount N width)) :
    ChunkCircuit.PreparedPorts (Chunk.intervalLength N width i.val) (PostInput N width d m) where
  inverse r c := .inl (.inr ⟨i, .inl (r, c)⟩)
  cross r c := .inl (.inr ⟨i, .inr (r, c)⟩)

private def postInputData (N width d m i : ℕ) :
    ChunkCircuit.DataPorts (Chunk.intervalLength N width i) (Fin d) (Fin m) (PostInput N width d m) :=
  canonicalDataPorts width i (fun x => .inl (.inl x))

private def stateInputPorts (N width d m : ℕ) : Matrix (Fin d) (Fin m) (PostInput N width d m) :=
  fun i c => .inr (i, c)

private def postBlock (subprograms : ChunkSubprogramFamily N width d m) (i : ℕ) :
    ScheduledChunkCode (FinDeltaCoordinate N d m ⊕ PreparedChunkPort N width) N width d m i :=
  if hi : i < chunkCount N width then
    let ops := subprograms ⟨i, hi⟩
    (ChunkCircuit.apply ops.stateProduct ops.residualProduct ops.outgoingProduct
      (inputCode (PostInput N width d m)) (postInputData N width d m i)
      (postPreparedPorts ⟨i, hi⟩) (stateInputPorts N width d m)).view (fun
        | .inl y => .inl y
        | .inr s => .inr (.inl s))
  else zeroOutputCode _ _

private theorem postBlock_correct (subprograms : ChunkSubprogramFamily N width d m)
    (i : ℕ) (hi : i < chunkCount N width) :
    ScheduledChunkComputes (preparedChunkCode subprograms) width i (postBlock subprograms i) := by
  intro input H port
  let k : Fin (chunkCount N width) := ⟨i, hi⟩
  let ops := subprograms k
  let C := (chunkOfFinInput input).scheduled width i
  let raw := Sum.elim input (Empty.elim : Empty → ℝ)
  let rawCode := inputCode (FinDeltaCoordinate N d m ⊕ Empty)
  let rawPorts := canonicalDataPorts width i
    (Sum.inl : FinDeltaCoordinate N d m → FinDeltaCoordinate N d m ⊕ Empty)
  let pc := ChunkCircuit.precompute ops.gram ops.inverse rawCode rawPorts
  let base := inputCode (PostInput N width d m)
  let data := postInputData N width d m i
  let pre := postPreparedPorts (d := d) (m := m) k
  let state := stateInputPorts N width d m
  let values := Sum.elim ((preparedChunkCode subprograms).value input) (fun p : StatePort d m => H p.1 p.2)
  have hrawData : rawPorts.evaluate rawCode raw = C := by
    apply canonicalDataPorts_evaluate
    intro x
    simp [rawCode, raw]
  have hdata : data.evaluate base values = C := by
    apply canonicalDataPorts_evaluate
    intro x
    simp [base, values]
  have hstate : evalMatrix base values state = H := by
    ext r c
    simp [evalMatrix, base, state, stateInputPorts, values]
  have hport (p : ChunkCircuit.PreparedIndex (Chunk.intervalLength N width i)) :
      base.value values (.inl (.inr ⟨k, p⟩)) = pc.value raw (.inl p) := by
    simp only [base, values, inputCode_value, Sum.elim_inl]
    simpa only [preBlock, dite_eq_left hi, Code.value_view, pc, ops, k, raw, rawCode, rawPorts] using
      preparedChunkCode_prepared_value subprograms k p input
  have hinvPorts : evalMatrix base values pre.inverse =
      evalMatrix pc raw (ChunkCircuit.PreparedPorts.named _ _).inverse := by
    ext r c
    exact hport (.inl (r, c))
  have hcrossPorts : evalMatrix base values pre.cross =
      evalMatrix pc raw (ChunkCircuit.PreparedPorts.named _ _).cross := by
    ext r c
    exact hport (.inr (r, c))
  have hinv : evalMatrix base values pre.inverse * (data.evaluate base values).residualMatrix = 1 := by
    rw [hinvPorts, hdata, ← hrawData]
    exact ChunkCircuit.precompute_leftInverse ops.gram ops.inverse rawCode rawPorts raw
  have hcross : evalMatrix base values pre.cross =
      Chunk.inclusiveLower ((data.evaluate base values).queries * (data.evaluate base values).keysᵀ) := by
    rw [hcrossPorts, hdata, ← hrawData]
    exact ChunkCircuit.precompute_cross ops.gram ops.inverse rawCode rawPorts raw
  cases port with
  | inl p =>
    change (postBlock subprograms i).value values (.inl p) = (C.evaluate H).1 p.1 p.2
    rw [Chunk.evaluate_correct]
    have h := ChunkCircuit.apply_value_readout ops.stateProduct ops.residualProduct ops.outgoingProduct
      base data pre state values hinv hcross p.1 p.2
    rw [hdata, hstate] at h
    simpa only [postBlock, dite_eq_left hi, Code.value_view] using h
  | inr p =>
    change (postBlock subprograms i).value values (.inr p) = (C.evaluate H).2 p.1 p.2
    rw [Chunk.evaluate_correct]
    have h := ChunkCircuit.apply_value_state ops.stateProduct ops.residualProduct ops.outgoingProduct
      base data pre state values hinv p.1 p.2
    rw [hdata, hstate] at h
    simpa only [postBlock, dite_eq_left hi, Code.value_view] using h

private theorem preStep_divisionFree (subprograms : ChunkSubprogramFamily N width d m)
    (i : ℕ) (hi : i < chunkCount N width) : (preStep subprograms i).program.DivisionFree := by
  change (preBlock subprograms i).DivisionFree
  rw [preBlock, dite_eq_left hi, Code.divisionFree_view]
  exact ChunkCircuit.precompute_divisionFree _ _ _ _ inputCode_divisionFree

private theorem postBlock_divisionFree (subprograms : ChunkSubprogramFamily N width d m)
    (i : ℕ) (hi : i < chunkCount N width) : (postBlock subprograms i).DivisionFree := by
  rw [postBlock, dite_eq_left hi, Code.divisionFree_view]
  exact ChunkCircuit.apply_divisionFree _ _ _ _ _ _ _ inputCode_divisionFree

/-- A circuit for the entire standard-index stream, using supplied matrix subprograms. -/
def compiledCanonicalDelta (hw : 0 < width) (subprograms : ChunkSubprogramFamily N width d m) :
    Code (FinDeltaCoordinate N d m) (Fin N × Fin m) :=
  canonicalScheduleOutputCode (preparedChunkCode subprograms) hw (postBlock subprograms)

theorem compiledCanonicalDelta_value (hw : 0 < width) (subprograms : ChunkSubprogramFamily N width d m)
    (input : FinDeltaCoordinate N d m → ℝ) (t : Fin N) (c : Fin m) :
    (compiledCanonicalDelta hw subprograms).value input (t, c) = finDeltaReadoutAt input t c :=
  canonicalScheduleOutputCode_value _ hw _ (postBlock_correct subprograms) input t c

theorem compiledCanonicalDelta_divisionFree (hw : 0 < width) (subprograms : ChunkSubprogramFamily N width d m) :
    (compiledCanonicalDelta hw subprograms).DivisionFree := by
  apply canonicalScheduleOutputCode_divisionFree _ hw _ _ (postBlock_divisionFree subprograms)
  exact prepareSchedule_divisionFree _ _ inputCode_divisionFree (preStep_divisionFree subprograms)

theorem compiledCanonicalDelta_computesFinBDROn (hw : 0 < width)
    (subprograms : ChunkSubprogramFamily N width d m) (β η : ℝ) :
    let code := compiledCanonicalDelta hw subprograms
    ComputesFinBDROn β η code.program (fun t c => code.port (t, c)) := by
  intro code input _

  have hdiv : code.program.DivisionFree := compiledCanonicalDelta_divisionFree hw subprograms
  exact ⟨code.program.standardRegularAt_of_divisionFree hdiv input,
    compiledCanonicalDelta_value hw subprograms input⟩

/-- Arithmetic work for preparation of one chunk with free input loads. -/
def ChunkSubprograms.preparationWork {n d m : ℕ} (ops : ChunkSubprograms n d m) : ℕ :=
  2 * ops.gram.program.arithmeticCount + n * n + ops.inverse.program.arithmeticCount

/-- Arithmetic work for applying one prepared chunk with free input loads. -/
def ChunkSubprograms.applicationWork {n d m : ℕ} (ops : ChunkSubprograms n d m) : ℕ :=
  2 * ops.stateProduct.program.arithmeticCount + 2 * ops.residualProduct.program.arithmeticCount +
    ops.outgoingProduct.program.arithmeticCount + 3 * (n * m) + d * m

theorem compiledCanonicalDelta_arithmeticCount_le (hw : 0 < width) (subprograms : ChunkSubprogramFamily N width d m)
    {Wpre Wpost : ℕ} (hpre : ∀ i, (subprograms i).preparationWork ≤ Wpre)
    (hpost : ∀ i, (subprograms i).applicationWork ≤ Wpost) :
    (compiledCanonicalDelta hw subprograms).arithmeticCount ≤ chunkCount N width * (Wpre + Wpost) := by
  have hp : (preparedChunkCode subprograms).arithmeticCount ≤ chunkCount N width * Wpre := by
    have h : ∀ i < chunkCount N width, (preStep subprograms i).program.arithmeticCount ≤ Wpre := by
      intro i hi
      change (preBlock subprograms i).arithmeticCount ≤ Wpre
      rw [preBlock, dite_eq_left hi, Code.arithmeticCount_view, ChunkCircuit.precompute_work, inputCode_arithmeticCount,
        zero_add]
      exact hpre ⟨i, hi⟩
    simpa only [preparedChunkCode, inputCode_arithmeticCount, zero_add] using
      prepareSchedule_arithmeticCount_le (inputCode (FinDeltaCoordinate N d m)) (preStep subprograms) h
  have h : ∀ i < chunkCount N width, (postBlock subprograms i).arithmeticCount ≤ Wpost := by
    intro i hi
    rw [postBlock, dite_eq_left hi, Code.arithmeticCount_view, ChunkCircuit.apply_work, inputCode_arithmeticCount,
      zero_add]
    simpa only [ChunkSubprograms.applicationWork, ChunkCircuit.ReadoutEntry, ChunkCircuit.StateEntry,
      Fintype.card_prod, Fintype.card_fin] using hpost ⟨i, hi⟩
  rw [Nat.mul_add]
  exact (canonicalScheduleOutputCode_arithmeticCount_le _ hw _ h).trans (Nat.add_le_add_right hp _)

def ChunkSubprograms.preparationDepth {n d m : ℕ} (ops : ChunkSubprograms n d m) : ℕ :=
  2 * ops.gram.depthBound + 1 + ops.inverse.depthBound

def ChunkSubprograms.applicationDepth {n d m : ℕ} (ops : ChunkSubprograms n d m) : ℕ :=
  2 * ops.stateProduct.depthBound + 2 * ops.residualProduct.depthBound + ops.outgoingProduct.depthBound + 4

/-- Preparation runs in parallel across the chunks. The prepared applications
advance the state in chronological order. -/
theorem compiledCanonicalDelta_depth_le (hw : 0 < width) (subprograms : ChunkSubprogramFamily N width d m)
    {Lpre Lpost : ℕ} (hpre : ∀ i, (subprograms i).preparationDepth ≤ Lpre)
    (hpost : ∀ i, (subprograms i).applicationDepth ≤ Lpost) :
    (compiledCanonicalDelta hw subprograms).program.depth ≤ Lpre + chunkCount N width * Lpost := by
  have hp : (preparedChunkCode subprograms).program.depth ≤ Lpre := by
    have h : ∀ i < chunkCount N width, (preStep subprograms i).program.depth ≤ Lpre := by
      intro i hi
      change (preBlock subprograms i).program.depth ≤ Lpre
      rw [preBlock, dite_eq_left hi, Code.depth_view]
      have hb := ChunkCircuit.precompute_depth_le (subprograms ⟨i, hi⟩).gram (subprograms ⟨i, hi⟩).inverse
        (inputCode (FinDeltaCoordinate N d m ⊕ Empty)) (canonicalDataPorts width i Sum.inl)
      exact (by simpa only [inputCode_depth, zero_add] using! hb :
        _ ≤ (subprograms ⟨i, hi⟩).preparationDepth).trans (hpre ⟨i, hi⟩)
    simpa only [preparedChunkCode, inputCode_depth, zero_add] using
      prepareSchedule_depth_le (inputCode (FinDeltaCoordinate N d m)) (preStep subprograms) h
  have h : ∀ i < chunkCount N width, (postBlock subprograms i).program.depth ≤ Lpost := by
    intro i hi
    let ops := subprograms ⟨i, hi⟩
    rw [postBlock, dite_eq_left hi, Code.depth_view]
    have hb := ChunkCircuit.apply_depth_le ops.stateProduct ops.residualProduct ops.outgoingProduct
      (inputCode (PostInput N width d m)) (postInputData N width d m i) (postPreparedPorts ⟨i, hi⟩)
      (stateInputPorts N width d m)
    exact (by simpa only [inputCode_depth, zero_add] using! hb : _ ≤ ops.applicationDepth).trans (hpost ⟨i, hi⟩)
  exact (canonicalScheduleOutputCode_depth_le _ hw _ h).trans (Nat.add_le_add_right hp _)

end MatrixComplexity.DeltaRule
