import MatrixComplexityLean.ArithmeticCircuitDivisionFree
import MatrixComplexityLean.DeltaCanonicalChunks

/-!
# Arithmetic circuits for a chronological Delta schedule

Each step reads a fixed bank of prepared data and the current state. It
replaces the state and installs its readouts without duplicating existing
arithmetic. Preparation does not read any previously prepared outputs, so
the preparations have maximum depth while the state updates add depth.
-/

noncomputable section

namespace MatrixComplexity.DeltaRule

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler

abbrev SchedulePorts (Q S Y : Type*) := (Q ⊕ S) ⊕ Y

/-- One finite program with named outgoing state and any readouts it writes. -/
structure ScheduleStep (Q S Y : Type*) where
  length : ℕ
  program : Program (Q ⊕ S) length
  nextState : S → Fin length
  output : Y → Option (Fin length)

variable {X Q S Y P : Type*}

namespace ScheduleStep

private def newPort (step : ScheduleStep Q S Y) :
    SchedulePorts Q S Y → Fin step.length ⊕ SchedulePorts Q S Y
  | .inl (.inl q) => .inr (.inl (.inl q))
  | .inl (.inr s) => .inl (step.nextState s)
  | .inr y => (step.output y).elim (.inr (.inr y)) Sum.inl

/-- Inline the step and reconnect the ports. An unwritten output keeps its wire. -/
def appendTo (step : ScheduleStep Q S Y) (c : Code X (SchedulePorts Q S Y)) :
    Code X (SchedulePorts Q S Y) :=
  (c.inlineProgram (step.program.renameInputs (Sum.inl : Q ⊕ S → SchedulePorts Q S Y))).view step.newPort

@[simp] theorem value_readOnly (step : ScheduleStep Q S Y) (c : Code X (SchedulePorts Q S Y))
    (input : X → ℝ) (q : Q) : (step.appendTo c).value input (.inl (.inl q)) =
      c.value input (.inl (.inl q)) := by
  simp [appendTo, newPort]

@[simp] theorem value_state (step : ScheduleStep Q S Y) (c : Code X (SchedulePorts Q S Y))
    (input : X → ℝ) (s : S) : (step.appendTo c).value input (.inl (.inr s)) =
      step.program.eval (fun p => c.value input (.inl p)) (step.nextState s) := by
  simp [appendTo, newPort, Function.comp_def]

theorem value_output (step : ScheduleStep Q S Y) (c : Code X (SchedulePorts Q S Y))
    (input : X → ℝ) (y : Y) : (step.appendTo c).value input (.inr y) =
      (step.output y).elim (c.value input (.inr y))
        (step.program.eval (fun p => c.value input (.inl p))) := by
  cases h : step.output y <;> simp [appendTo, newPort, h, Function.comp_def]

@[simp] theorem depth_readOnly (step : ScheduleStep Q S Y) (c : Code X (SchedulePorts Q S Y))
    (q : Q) : (step.appendTo c).portDepth (.inl (.inl q)) =
      c.portDepth (.inl (.inl q)) := by
  simp [appendTo, newPort]

theorem arithmeticCount_appendTo (step : ScheduleStep Q S Y) (c : Code X (SchedulePorts Q S Y)) :
    (step.appendTo c).arithmeticCount = c.arithmeticCount + step.program.arithmeticCount := by
  simp [appendTo, Code.inlineProgram_arithmeticCount]

theorem divisionFree_appendTo (step : ScheduleStep Q S Y) (c : Code X (SchedulePorts Q S Y)) :
    (step.appendTo c).DivisionFree ↔ c.DivisionFree ∧ step.program.DivisionFree := by
  simp [appendTo, Code.inlineProgram_divisionFree]

theorem depth_appendTo_le (step : ScheduleStep Q S Y) (c : Code X (SchedulePorts Q S Y)) :
    (step.appendTo c).program.depth ≤ c.program.depth + step.program.depth := by
  simpa [appendTo] using c.inlineProgram_depth_le
    (step.program.renameInputs (Sum.inl : Q ⊕ S → SchedulePorts Q S Y))

theorem depth_appendTo_le_of_inputs (step : ScheduleStep Q S Y) (c : Code X (SchedulePorts Q S Y))
    (d : ℕ) (h : ∀ p : Q ⊕ S, c.portDepth (.inl p) ≤ d) :
    (step.appendTo c).program.depth ≤ max c.program.depth (d + step.program.depth) := by
  have hreads := step.program.renameInputs_readsOnly (Sum.inl : Q ⊕ S → SchedulePorts Q S Y)
    (fun r => c.portDepth r ≤ d) h
  simpa [appendTo] using c.inlineProgram_depth_le_of_reads
    (step.program.renameInputs (Sum.inl : Q ⊕ S → SchedulePorts Q S Y)) d hreads

end ScheduleStep

/-- Add one zero register for the initial state and all not-yet-computed outputs. -/
def initializeSchedule (prepared : Code X Q) : Code X (SchedulePorts Q S Y) :=
  (prepared.constantWire 0).view fun
    | .inl (.inl q) => some q
    | .inl (.inr _) => none
    | .inr _ => none

@[simp] theorem initializeSchedule_readOnly_value (prepared : Code X Q) (input : X → ℝ) (q : Q) :
    (initializeSchedule (S := S) (Y := Y) prepared).value input (.inl (.inl q)) =
      prepared.value input q := by simp [initializeSchedule]

@[simp] theorem initializeSchedule_state_value (prepared : Code X Q) (input : X → ℝ) (s : S) :
    (initializeSchedule (Y := Y) prepared).value input (.inl (.inr s)) = 0 := by
  simp [initializeSchedule]

@[simp] theorem initializeSchedule_readOnly_depth (prepared : Code X Q) (q : Q) :
    (initializeSchedule (S := S) (Y := Y) prepared).portDepth (.inl (.inl q)) =
      prepared.portDepth q := by simp [initializeSchedule, Code.constantWire]

@[simp] theorem initializeSchedule_arithmeticCount (prepared : Code X Q) :
    (initializeSchedule (S := S) (Y := Y) prepared).arithmeticCount = prepared.arithmeticCount := by
  simp [initializeSchedule, Code.constantWire, Gate.arithmeticCost]

@[simp] theorem initializeSchedule_depth (prepared : Code X Q) :
    (initializeSchedule (S := S) (Y := Y) prepared).program.depth = prepared.program.depth := by
  simp [initializeSchedule, Code.constantWire, Gate.wireDepth, Gate.runWith]

@[simp] theorem initializeSchedule_divisionFree (prepared : Code X Q) :
    (initializeSchedule (S := S) (Y := Y) prepared).DivisionFree ↔ prepared.DivisionFree := by
  simp [initializeSchedule]

/-- Execute the first `n` finite step programs in order. -/
def runScheduleCode (initial : Code X (SchedulePorts Q S Y)) (steps : ℕ → ScheduleStep Q S Y) :
    ℕ → Code X (SchedulePorts Q S Y)
  | 0 => initial
  | n + 1 => (steps n).appendTo (runScheduleCode initial steps n)

@[simp] theorem runScheduleCode_readOnly_value (initial : Code X (SchedulePorts Q S Y))
    (steps : ℕ → ScheduleStep Q S Y) (n : ℕ) (input : X → ℝ) (q : Q) :
    (runScheduleCode initial steps n).value input (.inl (.inl q)) =
      initial.value input (.inl (.inl q)) := by
  induction n <;> simp [runScheduleCode, *]

@[simp] theorem runScheduleCode_readOnly_depth (initial : Code X (SchedulePorts Q S Y))
    (steps : ℕ → ScheduleStep Q S Y) (n : ℕ) (q : Q) :
    (runScheduleCode initial steps n).portDepth (.inl (.inl q)) =
      initial.portDepth (.inl (.inl q)) := by
  induction n <;> simp [runScheduleCode, *]

/-- Retaining a port through later steps emits no copies or additional work. -/
theorem runScheduleCode_output_preserved (initial : Code X (SchedulePorts Q S Y))
    (steps : ℕ → ScheduleStep Q S Y) (input : X → ℝ) (y : Y) {first n : ℕ} (hfirst : first ≤ n)
    (h : ∀ i, first ≤ i → i < n → (steps i).output y = none) :
    (runScheduleCode initial steps n).value input (.inr y) =
      (runScheduleCode initial steps first).value input (.inr y) := by
  induction n with
  | zero => have he : first = 0 := Nat.eq_zero_of_le_zero hfirst; subst first; rfl
  | succ n ih =>
    by_cases he : first = n + 1
    · subst first
      rfl
    have hfirst' : first ≤ n := by omega
    rw [runScheduleCode, ScheduleStep.value_output, h n hfirst' (Nat.lt_succ_self n)]
    exact ih hfirst' (fun i hi hlt => h i hi (hlt.trans (Nat.lt_succ_self n)))

theorem runScheduleCode_arithmeticCount_le (initial : Code X (SchedulePorts Q S Y))
    (steps : ℕ → ScheduleStep Q S Y) {n W : ℕ}
    (h : ∀ i < n, (steps i).program.arithmeticCount ≤ W) :
    (runScheduleCode initial steps n).arithmeticCount ≤ initial.arithmeticCount + n * W := by
  induction n with
  | zero => simp [runScheduleCode]
  | succ n ih =>
    rw [runScheduleCode, ScheduleStep.arithmeticCount_appendTo, Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.add_le_add (ih (fun i hi => h i (hi.trans (Nat.lt_succ_self n))))
      (h n (Nat.lt_succ_self n))

theorem runScheduleCode_depth_le (initial : Code X (SchedulePorts Q S Y))
    (steps : ℕ → ScheduleStep Q S Y) {n L : ℕ} (h : ∀ i < n, (steps i).program.depth ≤ L) :
    (runScheduleCode initial steps n).program.depth ≤ initial.program.depth + n * L := by
  induction n with
  | zero => simp [runScheduleCode]
  | succ n ih =>
    rw [runScheduleCode, Nat.succ_mul, ← Nat.add_assoc]
    apply ((steps n).depth_appendTo_le _).trans
    exact Nat.add_le_add (ih (fun i hi => h i (hi.trans (Nat.lt_succ_self n))))
      (h n (Nat.lt_succ_self n))

theorem runScheduleCode_divisionFree (initial : Code X (SchedulePorts Q S Y))
    (steps : ℕ → ScheduleStep Q S Y) {n : ℕ} (hi : initial.DivisionFree)
    (h : ∀ i < n, (steps i).program.DivisionFree) : (runScheduleCode initial steps n).DivisionFree := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    rw [runScheduleCode, ScheduleStep.divisionFree_appendTo]
    exact ⟨ih (fun i hi => h i (hi.trans (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)⟩

/-- Preparation steps read only the invariant input ports. Their depths are
combined by a maximum, even though their instructions are emitted in order. -/
theorem runScheduleCode_parallel_depth (initial : Code X (SchedulePorts Q Empty Y))
    (steps : ℕ → ScheduleStep Q Empty Y) {n d L : ℕ}
    (hinput : ∀ q, initial.portDepth (.inl (.inl q)) ≤ d)
    (h : ∀ i < n, (steps i).program.depth ≤ L) :
    (runScheduleCode initial steps n).program.depth ≤ max initial.program.depth (d + L) := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    have hr (p : Q ⊕ Empty) : (runScheduleCode initial steps n).portDepth (.inl p) ≤ d := by
      cases p with
      | inl q => simpa only [runScheduleCode_readOnly_depth] using hinput q
      | inr e => exact e.elim
    rw [runScheduleCode]
    apply ((steps n).depth_appendTo_le_of_inputs _ d hr).trans
    apply max_le
    · exact ih (fun i hi => h i (hi.trans (Nat.lt_succ_self n)))
    · exact (Nat.add_le_add_left (h n (Nat.lt_succ_self n)) d).trans (le_max_right _ _)

/-- Keep all raw input wires and all completed preparations. -/
def prepareSchedule (raw : Code X Q) (steps : ℕ → ScheduleStep Q Empty P) (count : ℕ) :
    Code X (Q ⊕ P) :=
  (runScheduleCode (initializeSchedule raw) steps count).view fun
    | .inl q => .inl (.inl q)
    | .inr p => .inr p

@[simp] theorem prepareSchedule_raw_value (raw : Code X Q) (steps : ℕ → ScheduleStep Q Empty P)
    (count : ℕ) (input : X → ℝ) (q : Q) :
    (prepareSchedule raw steps count).value input (.inl q) = raw.value input q := by
  simp [prepareSchedule]

/-- A completed preparation is the isolated step evaluation on the raw inputs. -/
theorem prepareSchedule_value_of_written (raw : Code X Q) (steps : ℕ → ScheduleStep Q Empty P)
    {i count : ℕ} (hi : i < count) (input : X → ℝ) (p : P) (r : Fin (steps i).length)
    (hwrite : (steps i).output p = some r)
    (hkeep : ∀ j, i < j → j < count → (steps j).output p = none) :
    (prepareSchedule raw steps count).value input (.inr p) =
      (steps i).program.eval (Sum.elim (raw.value input) Empty.elim) r := by
  let initial := initializeSchedule (S := Empty) (Y := P) raw
  change (runScheduleCode initial steps count).value input (.inr p) = _
  rw [runScheduleCode_output_preserved initial steps input p (Nat.succ_le_of_lt hi) hkeep,
    runScheduleCode, ScheduleStep.value_output, hwrite]
  have hinputs : (fun q : Q ⊕ Empty => (runScheduleCode initial steps i).value input (.inl q)) =
      Sum.elim (raw.value input) Empty.elim := by
    funext q
    cases q with
    | inl q => simp [initial]
    | inr e => exact e.elim
  rw [hinputs]
  rfl

theorem prepareSchedule_depth_le (raw : Code X Q) (steps : ℕ → ScheduleStep Q Empty P)
    {count L : ℕ} (h : ∀ i < count, (steps i).program.depth ≤ L) :
    (prepareSchedule raw steps count).program.depth ≤ raw.program.depth + L := by
  have hread (q : Q) : (initializeSchedule (S := Empty) (Y := P) raw).portDepth (.inl (.inl q)) ≤
      raw.program.depth := by simpa only [initializeSchedule_readOnly_depth] using raw.portDepth_le_depth q
  have hd := runScheduleCode_parallel_depth (initializeSchedule raw) steps hread h
  simpa [prepareSchedule, max_eq_right (Nat.le_add_right _ _)] using hd

theorem prepareSchedule_arithmeticCount_le (raw : Code X Q) (steps : ℕ → ScheduleStep Q Empty P)
    {count W : ℕ} (h : ∀ i < count, (steps i).program.arithmeticCount ≤ W) :
    (prepareSchedule raw steps count).arithmeticCount ≤ raw.arithmeticCount + count * W := by
  simpa [prepareSchedule] using runScheduleCode_arithmeticCount_le (initializeSchedule raw) steps h

theorem prepareSchedule_divisionFree (raw : Code X Q) (steps : ℕ → ScheduleStep Q Empty P)
    {count : ℕ} (hr : raw.DivisionFree) (h : ∀ i < count, (steps i).program.DivisionFree) :
    (prepareSchedule raw steps count).DivisionFree := by
  simpa [prepareSchedule] using runScheduleCode_divisionFree (initializeSchedule raw) steps
    (by simpa only [initializeSchedule_divisionFree] using hr) h

/-- Prepare independent data, then thread the state through the prepared steps. -/
def twoPhaseSchedule (raw : Code X Q) (pre : ℕ → ScheduleStep Q Empty P)
    (post : ℕ → ScheduleStep (Q ⊕ P) S Y) (prepareCount runCount : ℕ) :
    Code X (SchedulePorts (Q ⊕ P) S Y) :=
  runScheduleCode (initializeSchedule (prepareSchedule raw pre prepareCount)) post runCount

theorem twoPhaseSchedule_depth_le (raw : Code X Q) (pre : ℕ → ScheduleStep Q Empty P)
    (post : ℕ → ScheduleStep (Q ⊕ P) S Y) {prepareCount runCount Lpre Lpost : ℕ}
    (hpre : ∀ i < prepareCount, (pre i).program.depth ≤ Lpre)
    (hpost : ∀ i < runCount, (post i).program.depth ≤ Lpost) :
    (twoPhaseSchedule raw pre post prepareCount runCount).program.depth ≤
      raw.program.depth + Lpre + runCount * Lpost := by
  unfold twoPhaseSchedule
  apply (runScheduleCode_depth_le (initializeSchedule (prepareSchedule raw pre prepareCount)) post hpost).trans
  rw [initializeSchedule_depth]
  exact Nat.add_le_add_right (prepareSchedule_depth_le raw pre hpre) _

theorem twoPhaseSchedule_arithmeticCount_le (raw : Code X Q) (pre : ℕ → ScheduleStep Q Empty P)
    (post : ℕ → ScheduleStep (Q ⊕ P) S Y) {prepareCount runCount Wpre Wpost : ℕ}
    (hpre : ∀ i < prepareCount, (pre i).program.arithmeticCount ≤ Wpre)
    (hpost : ∀ i < runCount, (post i).program.arithmeticCount ≤ Wpost) :
    (twoPhaseSchedule raw pre post prepareCount runCount).arithmeticCount ≤
      raw.arithmeticCount + prepareCount * Wpre + runCount * Wpost := by
  unfold twoPhaseSchedule
  apply (runScheduleCode_arithmeticCount_le (initializeSchedule (prepareSchedule raw pre prepareCount)) post hpost).trans
  rw [initializeSchedule_arithmeticCount]
  exact Nat.add_le_add_right (prepareSchedule_arithmeticCount_le raw pre hpre) _

theorem twoPhaseSchedule_divisionFree (raw : Code X Q) (pre : ℕ → ScheduleStep Q Empty P)
    (post : ℕ → ScheduleStep (Q ⊕ P) S Y) {prepareCount runCount : ℕ} (hr : raw.DivisionFree)
    (hpre : ∀ i < prepareCount, (pre i).program.DivisionFree)
    (hpost : ∀ i < runCount, (post i).program.DivisionFree) :
    (twoPhaseSchedule raw pre post prepareCount runCount).DivisionFree :=
  runScheduleCode_divisionFree _ _
    ((initializeSchedule_divisionFree _).2 (prepareSchedule_divisionFree raw pre hr hpre)) hpost

section Canonical

variable {N d m : ℕ}

abbrev StatePort (d m : ℕ) := Fin d × Fin m
abbrev ScheduledOutput (N width m : ℕ) :=
  Σ i : ℕ, Fin (Chunk.intervalLength N width i) × Fin m

/-- One chunk circuit reads the prepared ports and state, and returns the chunk's
readouts together with its outgoing state. -/
abbrev ScheduledChunkCode (Q : Type*) (N width d m i : ℕ) :=
  Code (Q ⊕ StatePort d m)
    ((Fin (Chunk.intervalLength N width i) × Fin m) ⊕ StatePort d m)

private def chunkScheduleStep (width i : ℕ) (block : ScheduledChunkCode Q N width d m i) :
    ScheduleStep Q (StatePort d m) (ScheduledOutput N width m) where
  length := block.length
  program := block.program
  nextState s := block.port (.inr s)
  output y := if h : y.1 = i then
    let j := Fin.cast (congrArg (Chunk.intervalLength N width) h) y.2.1
    some (block.port (.inl (j, y.2.2)))
    else none

/-- The specification of a single state-dependent chunk with its prepared wires. -/
def ScheduledChunkComputes (prepared : Code (FinDeltaCoordinate N d m) Q) (width i : ℕ)
    (block : ScheduledChunkCode Q N width d m i) : Prop :=
  ∀ (input : FinDeltaCoordinate N d m → ℝ) (H : Matrix (Fin d) (Fin m) ℝ) port,
    let result := ((chunkOfFinInput input).scheduled width i).evaluate H
    block.value (Sum.elim (prepared.value input) (fun x => H x.1 x.2)) port =
      port.elim (fun x => result.1 x.1 x.2) (fun x => result.2 x.1 x.2)

private def canonicalRun (prepared : Code (FinDeltaCoordinate N d m) Q) (width : ℕ)
    (blocks : ∀ i, ScheduledChunkCode Q N width d m i) (n : ℕ) :
    Code (FinDeltaCoordinate N d m) (SchedulePorts Q (StatePort d m) (ScheduledOutput N width m)) :=
  runScheduleCode (initializeSchedule prepared) (fun i => chunkScheduleStep width i (blocks i)) n

private theorem canonicalRun_inputs (prepared : Code (FinDeltaCoordinate N d m) Q) (width : ℕ)
    (blocks : ∀ i, ScheduledChunkCode Q N width d m i) (n : ℕ)
    (input : FinDeltaCoordinate N d m → ℝ) (H : Matrix (Fin d) (Fin m) ℝ)
    (hs : ∀ i c, (canonicalRun prepared width blocks n).value input (.inl (.inr (i, c))) = H i c) :
    (fun p : Q ⊕ StatePort d m => (canonicalRun prepared width blocks n).value input (.inl p)) =
      Sum.elim (prepared.value input) (fun x => H x.1 x.2) := by
  funext p
  cases p with
  | inl q => simp [canonicalRun]
  | inr x => exact hs x.1 x.2

private theorem canonicalRun_state (prepared : Code (FinDeltaCoordinate N d m) Q) (width : ℕ)
    (blocks : ∀ i, ScheduledChunkCode Q N width d m i)
    (hblocks : ∀ i < chunkCount N width, ScheduledChunkComputes prepared width i (blocks i))
    (input : FinDeltaCoordinate N d m → ℝ) {n : ℕ} (hn : n ≤ chunkCount N width) :
    ((fun i c => (canonicalRun prepared width blocks n).value input (.inl (.inr (i, c)))) :
      Matrix (Fin d) (Fin m) ℝ) =
      (chunkOfFinInput input).evaluateSchedule width 0 n := by
  induction n with
  | zero =>
    funext i c
    simp [canonicalRun, runScheduleCode, Chunk.evaluateSchedule]
  | succ n ih =>
    have hlt : n < chunkCount N width := hn
    let H := (chunkOfFinInput input).evaluateSchedule width 0 n
    have hs := ih hlt.le
    have hinput := canonicalRun_inputs prepared width blocks n input H
      (fun row col => congrFun (congrFun hs row) col)
    funext i c
    change ((chunkScheduleStep width n (blocks n)).appendTo (canonicalRun prepared width blocks n)).value
        input (.inl (.inr (i, c))) = _
    rw [ScheduleStep.value_state, hinput, Chunk.evaluateSchedule]
    exact hblocks n hlt input H (.inr (i, c))

private theorem canonicalRun_readout (prepared : Code (FinDeltaCoordinate N d m) Q) (width : ℕ)
    (blocks : ∀ i, ScheduledChunkCode Q N width d m i)
    (hblocks : ∀ i < chunkCount N width, ScheduledChunkComputes prepared width i (blocks i))
    (input : FinDeltaCoordinate N d m → ℝ) {i : ℕ} (hi : i < chunkCount N width)
    (j : Fin (Chunk.intervalLength N width i)) (c : Fin m) :
    (canonicalRun prepared width blocks (chunkCount N width)).value input (.inr ⟨i, (j, c)⟩) =
      finDeltaReadoutAt input (Chunk.scheduledIndex (steps := N) width i j) c := by
  let y : ScheduledOutput N width m := ⟨i, (j, c)⟩
  have hpres := runScheduleCode_output_preserved (initializeSchedule prepared)
    (fun k => chunkScheduleStep width k (blocks k)) input y (Nat.succ_le_of_lt hi) (by
      intro k hk _
      simp [chunkScheduleStep, y, show i ≠ k by omega])
  change (canonicalRun prepared width blocks (chunkCount N width)).value input (.inr y) = _
  rw [show (canonicalRun prepared width blocks (chunkCount N width)).value input (.inr y) =
    (canonicalRun prepared width blocks (i + 1)).value input (.inr y) from hpres]
  let H := (chunkOfFinInput input).evaluateSchedule width 0 i
  have hs := canonicalRun_state prepared width blocks hblocks input hi.le
  have hinput := canonicalRun_inputs prepared width blocks i input H
    (fun row col => congrFun (congrFun hs row) col)
  change ((chunkScheduleStep width i (blocks i)).appendTo (canonicalRun prepared width blocks i)).value
      input (.inr y) = _
  rw [ScheduleStep.value_output, hinput]
  have hwrite : (chunkScheduleStep width i (blocks i)).output y = some ((blocks i).port (.inl (j, c))) := by
    simp [chunkScheduleStep, y]
  rw [hwrite]
  exact (hblocks i hi input H (.inl (j, c))).trans (chunkOfFinInput_scheduled_readout input width i j c)

private def scheduledLocation (width : ℕ) (hw : 0 < width) (t : Fin N) :
    Σ i : ℕ, Fin (Chunk.intervalLength N width i) := by
  classical
  let h := Chunk.exists_scheduledIndex hw t
  exact ⟨h.choose, h.choose_spec.2.choose⟩

private theorem scheduledLocation_lt (width : ℕ) (hw : 0 < width) (t : Fin N) :
    (scheduledLocation width hw t).1 < chunkCount N width :=
  (Chunk.exists_scheduledIndex hw t).choose_spec.1

private theorem scheduledLocation_index (width : ℕ) (hw : 0 < width) (t : Fin N) :
    Chunk.scheduledIndex width (scheduledLocation width hw t).1 (scheduledLocation width hw t).2 = t :=
  (Chunk.exists_scheduledIndex hw t).choose_spec.2.choose_spec

/-- Wire each canonical output to its scheduled position. -/
def canonicalScheduleOutputCode (prepared : Code (FinDeltaCoordinate N d m) Q) {width : ℕ}
    (hw : 0 < width) (blocks : ∀ i, ScheduledChunkCode Q N width d m i) :
    Code (FinDeltaCoordinate N d m) (Fin N × Fin m) :=
  (canonicalRun prepared width blocks (chunkCount N width)).view fun z =>
    let slot := scheduledLocation width hw z.1
    .inr ⟨slot.1, (slot.2, z.2)⟩

theorem canonicalScheduleOutputCode_value (prepared : Code (FinDeltaCoordinate N d m) Q) {width : ℕ}
    (hw : 0 < width) (blocks : ∀ i, ScheduledChunkCode Q N width d m i)
    (hblocks : ∀ i < chunkCount N width, ScheduledChunkComputes prepared width i (blocks i))
    (input : FinDeltaCoordinate N d m → ℝ) (t : Fin N) (c : Fin m) :
    (canonicalScheduleOutputCode prepared hw blocks).value input (t, c) = finDeltaReadoutAt input t c := by
  let slot := scheduledLocation width hw t
  change (canonicalRun prepared width blocks (chunkCount N width)).value input (.inr ⟨slot.1, (slot.2, c)⟩) = _
  exact (canonicalRun_readout prepared width blocks hblocks input (scheduledLocation_lt width hw t) slot.2 c).trans
    (congrArg (fun time => finDeltaReadoutAt input time c) (scheduledLocation_index width hw t))

theorem canonicalScheduleOutputCode_arithmeticCount_le (prepared : Code (FinDeltaCoordinate N d m) Q)
    {width W : ℕ} (hw : 0 < width) (blocks : ∀ i, ScheduledChunkCode Q N width d m i)
    (h : ∀ i < chunkCount N width, (blocks i).arithmeticCount ≤ W) :
    (canonicalScheduleOutputCode prepared hw blocks).arithmeticCount ≤
      prepared.arithmeticCount + chunkCount N width * W := by
  simpa [canonicalScheduleOutputCode, canonicalRun] using
    runScheduleCode_arithmeticCount_le (initializeSchedule prepared)
      (fun i => chunkScheduleStep width i (blocks i)) h

theorem canonicalScheduleOutputCode_depth_le (prepared : Code (FinDeltaCoordinate N d m) Q)
    {width L : ℕ} (hw : 0 < width) (blocks : ∀ i, ScheduledChunkCode Q N width d m i)
    (h : ∀ i < chunkCount N width, (blocks i).program.depth ≤ L) :
    (canonicalScheduleOutputCode prepared hw blocks).program.depth ≤
      prepared.program.depth + chunkCount N width * L := by
  simpa [canonicalScheduleOutputCode, canonicalRun] using
    runScheduleCode_depth_le (initializeSchedule prepared) (fun i => chunkScheduleStep width i (blocks i)) h

theorem canonicalScheduleOutputCode_divisionFree (prepared : Code (FinDeltaCoordinate N d m) Q)
    {width : ℕ} (hw : 0 < width) (blocks : ∀ i, ScheduledChunkCode Q N width d m i) (hp : prepared.DivisionFree)
    (h : ∀ i < chunkCount N width, (blocks i).DivisionFree) :
    (canonicalScheduleOutputCode prepared hw blocks).DivisionFree := by
  simpa [canonicalScheduleOutputCode, canonicalRun] using
    runScheduleCode_divisionFree (initializeSchedule prepared) (fun i => chunkScheduleStep width i (blocks i))
      ((initializeSchedule_divisionFree prepared).2 hp) h

/-- Division-free scheduled chunks compute the finite Delta map on the whole promised domain. -/
theorem canonicalScheduleOutputCode_computesFinBDROn (prepared : Code (FinDeltaCoordinate N d m) Q)
    {width : ℕ} (hw : 0 < width) (blocks : ∀ i, ScheduledChunkCode Q N width d m i) (β η : ℝ)
    (hblocks : ∀ i < chunkCount N width, ScheduledChunkComputes prepared width i (blocks i))
    (hp : prepared.DivisionFree) (hd : ∀ i < chunkCount N width, (blocks i).DivisionFree) :
    let c := canonicalScheduleOutputCode prepared hw blocks
    ComputesFinBDROn β η c.program (fun t j => c.port (t, j)) := by
  intro _ input _
  let c := canonicalScheduleOutputCode prepared hw blocks
  have hdiv : c.program.DivisionFree := canonicalScheduleOutputCode_divisionFree prepared hw blocks hp hd
  exact ⟨c.program.standardRegularAt_of_divisionFree hdiv input,
    canonicalScheduleOutputCode_value prepared hw blocks hblocks input⟩

end Canonical

end MatrixComplexity.DeltaRule
