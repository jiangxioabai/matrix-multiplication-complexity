import MatrixComplexityLean.ArithmeticCircuitDivisionFree
import MatrixComplexityLean.DeltaBlockTriangularInverse
import Mathlib.Data.Fintype.EquivFin

/-!
# Arithmetic matrix subprograms on named ports

The provider contains an actual division-free program and bounds on its
arithmetic count and dependency depth. Inlining exposes the matrix entries
and keeps the values and depths of all earlier ports.
-/

noncomputable section

namespace MatrixComplexity.DeltaRule

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler

variable {X P A I J K : Type*}

abbrev MatrixProductInput (I J K : Type*) := (I × J) ⊕ (J × K)

def matrixProductInput {U : Type*} (L : Matrix I J U) (R : Matrix J K U) : MatrixProductInput I J K → U :=
  Sum.elim (fun p => L p.1 p.2) (fun p => R p.1 p.2)

structure MatrixProgram (A I J : Type*) where
  registers : ℕ
  program : Program A registers
  output : I → J → Fin registers
  divisionFree : program.DivisionFree
  workBound : ℕ
  depthBound : ℕ
  work_le : program.arithmeticCount ≤ workBound
  depth_le : program.depth ≤ depthBound

def MatrixProgram.evaluate (f : MatrixProgram A I J) (input : A → ℝ) : Matrix I J ℝ :=
  fun i j => f.program.eval input (f.output i j)

structure MatrixProductCircuit (I J K : Type*) [Fintype J]
    extends MatrixProgram (MatrixProductInput I J K) I K where
  correct (L : Matrix I J ℝ) (R : Matrix J K ℝ) : toMatrixProgram.evaluate (matrixProductInput L R) = L * R

structure UnitLowerInverseCircuit (n : ℕ) extends MatrixProgram (Fin n × Fin n) (Fin n) (Fin n) where
  leftInverse (M : Matrix (Fin n) (Fin n) ℝ) (h : UnitLowerTriangular M) :
    toMatrixProgram.evaluate (fun p => M p.1 p.2) * M = 1

/-- Use an already constructed rectangular product as an inlining provider. -/
def MatrixProductCircuit.ofCode [Fintype J] (c : Code (MatrixProductInput I J K) (I × K))
    (hfree : c.DivisionFree) (work depth : ℕ) (hwork : c.arithmeticCount ≤ work)
    (hdepth : c.program.depth ≤ depth)
    (hvalid : ∀ (L : Matrix I J ℝ) (R : Matrix J K ℝ) i k,
      c.value (matrixProductInput L R) (i, k) = (L * R) i k) : MatrixProductCircuit I J K where
  toMatrixProgram := ⟨c.length, c.program, fun i k => c.port (i, k), hfree, work, depth, hwork, hdepth⟩
  correct := by
    intro L R
    ext i k
    exact hvalid L R i k

def MatrixProgram.inlineOn (f : MatrixProgram A I J) (c : Code X P) (read : A → P) :
    Code X ((I × J) ⊕ P) :=
  (c.inlineProgram (f.program.renameInputs read)).view (Sum.map (fun p => f.output p.1 p.2) id)

@[simp] theorem MatrixProgram.inlineOn_value_outer (f : MatrixProgram A I J) (c : Code X P)
    (read : A → P) (input : X → ℝ) (p : P) :
    (f.inlineOn c read).value input (.inr p) = c.value input p := by
  simp [MatrixProgram.inlineOn]

@[simp] theorem MatrixProgram.inlineOn_value_output (f : MatrixProgram A I J) (c : Code X P)
    (read : A → P) (input : X → ℝ) (i : I) (j : J) :
    (f.inlineOn c read).value input (.inl (i, j)) = f.evaluate (c.value input ∘ read) i j := by
  simp [MatrixProgram.inlineOn, MatrixProgram.evaluate]

@[simp] theorem MatrixProgram.inlineOn_portDepth_outer (f : MatrixProgram A I J) (c : Code X P)
    (read : A → P) (p : P) : (f.inlineOn c read).portDepth (.inr p) = c.portDepth p := by
  simp [MatrixProgram.inlineOn]

theorem MatrixProgram.inlineOn_portDepth_output_le (f : MatrixProgram A I J) (c : Code X P)
    (read : A → P) (d : ℕ) (h : ∀ a, c.portDepth (read a) ≤ d) (i : I) (j : J) :
    (f.inlineOn c read).portDepth (.inl (i, j)) ≤ d + f.depthBound := by
  have hreads := f.program.renameInputs_readsOnly read (fun p => c.portDepth p ≤ d) h
  have hout := c.inlineProgram_depth_register_of_reads (f.program.renameInputs read) (f.output i j) d hreads
  rw [Program.wireDepth_renameInputs] at hout
  exact hout.trans (Nat.add_le_add_left ((f.program.wireDepth_le_depth _).trans f.depth_le) _)

@[simp] theorem MatrixProgram.inlineOn_arithmeticCount (f : MatrixProgram A I J) (c : Code X P)
    (read : A → P) : (f.inlineOn c read).arithmeticCount = c.arithmeticCount + f.program.arithmeticCount := by
  simp [MatrixProgram.inlineOn, Code.inlineProgram_arithmeticCount]

theorem MatrixProgram.inlineOn_depth_le (f : MatrixProgram A I J) (c : Code X P)
    (read : A → P) (d : ℕ) (h : ∀ a, c.portDepth (read a) ≤ d) :
    (f.inlineOn c read).program.depth ≤ max c.program.depth (d + f.depthBound) := by
  have hreads := f.program.renameInputs_readsOnly read (fun p => c.portDepth p ≤ d) h
  have hd := c.inlineProgram_depth_le_of_reads (f.program.renameInputs read) d hreads
  rw [Program.depth_renameInputs] at hd
  exact hd.trans (max_le_max le_rfl (Nat.add_le_add_left f.depth_le _))

theorem MatrixProgram.inlineOn_depth_le_add (f : MatrixProgram A I J) (c : Code X P)
    (read : A → P) : (f.inlineOn c read).program.depth ≤ c.program.depth + f.depthBound :=
  (f.inlineOn_depth_le c read c.program.depth (fun a => c.portDepth_le_depth (read a))).trans
    (max_le (Nat.le_add_right _ _) le_rfl)

theorem MatrixProgram.inlineOn_divisionFree (f : MatrixProgram A I J) (c : Code X P)
    (read : A → P) (hc : c.DivisionFree) : (f.inlineOn c read).DivisionFree := by
  simp only [MatrixProgram.inlineOn, Code.divisionFree_view, Code.inlineProgram_divisionFree,
    Program.divisionFree_renameInputs]
  exact ⟨hc, f.divisionFree⟩

def evalMatrix (c : Code X P) (input : X → ℝ) (ports : Matrix I J P) : Matrix I J ℝ :=
  fun i j => c.value input (ports i j)

theorem MatrixProductCircuit.inlineOn_mul [Fintype J] (f : MatrixProductCircuit I J K)
    (c : Code X P) (L : Matrix I J P) (R : Matrix J K P) (input : X → ℝ) (i : I) (j : K) :
    (f.toMatrixProgram.inlineOn c (matrixProductInput L R)).value input (.inl (i, j)) =
      (evalMatrix c input L * evalMatrix c input R) i j := by
  rw [MatrixProgram.inlineOn_value_output]
  have hinput : (c.value input ∘ matrixProductInput L R) =
      matrixProductInput (evalMatrix c input L) (evalMatrix c input R) := by
    funext p
    cases p <;> rfl
  rw [hinput, f.correct]

/-- An entrywise operation on two already available wires. -/
inductive EntryOp
  | add | sub | mul

def EntryOp.evaluate : EntryOp → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

private def EntryOp.gate {n : ℕ} (a b : Fin n) : EntryOp → Gate X n
  | .add => .add a b
  | .sub => .sub a b
  | .mul => .binary Binary.mul a b

private def EntryOp.emit (op : EntryOp) (c : Code X P) (a b : P) : Code X (Option P) :=
  c.append (op.gate (c.port a) (c.port b))

@[simp] private theorem EntryOp.emit_value (op : EntryOp) (c : Code X P) (a b : P)
    (input : X → ℝ) : (op.emit c a b).value input none = op.evaluate (c.value input a) (c.value input b) := by
  rw [EntryOp.emit, Code.value_append_new]
  cases op <;> rfl

@[simp] private theorem EntryOp.emit_depth (op : EntryOp) (c : Code X P) (a b : P) :
    (op.emit c a b).portDepth none = max (c.portDepth a) (c.portDepth b) + 1 := by
  rw [EntryOp.emit, Code.portDepth_append_new]
  cases op <;> rfl

@[simp] private theorem EntryOp.emit_work (op : EntryOp) (c : Code X P) (a b : P) :
    (op.emit c a b).arithmeticCount = c.arithmeticCount + 1 := by
  cases op <;> rfl

private def zipFin (op : EntryOp) (c : Code X P) : (n : ℕ) → (Fin n → P) → (Fin n → P) →
    Code X (Fin n ⊕ P)
  | 0, _, _ => c.view (fun
      | .inl i => Fin.elim0 i
      | .inr p => p)
  | n + 1, A, B =>
    let prev := zipFin op c n (fun i => A i.succ) (fun i => B i.succ)
    (op.emit prev (.inr (A 0)) (.inr (B 0))).view (fun
      | .inl i => Fin.cases none (fun j => some (.inl j)) i
      | .inr p => some (.inr p))

private theorem zipFin_spec (op : EntryOp) (c : Code X P) (n : ℕ) (A B : Fin n → P) :
    let f := zipFin op c n A B
    (∀ input p, f.value input (.inr p) = c.value input p) ∧
      (∀ input i, f.value input (.inl i) = op.evaluate (c.value input (A i)) (c.value input (B i))) ∧
      (∀ p, f.portDepth (.inr p) = c.portDepth p) ∧
      (∀ i, f.portDepth (.inl i) = max (c.portDepth (A i)) (c.portDepth (B i)) + 1) ∧
      f.arithmeticCount = c.arithmeticCount + n := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun _ i => Fin.elim0 i, fun _ => rfl, fun i => Fin.elim0 i, rfl⟩
  | succ n ih =>
    let prev := zipFin op c n (fun i => A i.succ) (fun i => B i.succ)
    let next := op.emit prev (.inr (A 0)) (.inr (B 0))
    obtain ⟨hv, hnew, hd, hdnew, hc⟩ := ih (fun i => A i.succ) (fun i => B i.succ)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro input p
      change next.value input (some (.inr p)) = _
      simp [next, EntryOp.emit, prev, hv]
    · intro input i
      refine Fin.cases ?_ (fun j => ?_) i
      · change next.value input none = _
        simp [next, prev, hv]
      · change next.value input (some (.inl j)) = _
        simp [next, EntryOp.emit, prev, hnew]
    · intro p
      change next.portDepth (some (.inr p)) = _
      simp [next, EntryOp.emit, prev, hd]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change next.portDepth none = _
        simp [next, prev, hd]
      · change next.portDepth (some (.inl j)) = _
        simp [next, EntryOp.emit, prev, hdnew]
    · change next.arithmeticCount = _
      simp [next, prev, hc, Nat.add_assoc]

private theorem zipFin_program_depth (op : EntryOp) (c : Code X P) (n : ℕ) (A B : Fin n → P)
    (d : ℕ) (hA : ∀ i, c.portDepth (A i) ≤ d) (hB : ∀ i, c.portDepth (B i) ≤ d) :
    (zipFin op c n A B).program.depth ≤ max c.program.depth (d + 1) := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    let prev := zipFin op c n (fun i => A i.succ) (fun i => B i.succ)
    have hp := ih (fun i => A i.succ) (fun i => B i.succ) (fun i => hA i.succ) (fun i => hB i.succ)
    have hd := (zipFin_spec op c n (fun i => A i.succ) (fun i => B i.succ)).2.2.1
    have hg : (op.gate (X := X) (prev.port (.inr (A 0))) (prev.port (.inr (B 0)))).wireDepth prev.program.wireDepth =
        max (prev.portDepth (.inr (A 0))) (prev.portDepth (.inr (B 0))) + 1 := by cases op <;> rfl
    change (op.emit prev (.inr (A 0)) (.inr (B 0))).program.depth ≤ _
    have hA₀ : prev.portDepth (.inr (A 0)) = c.portDepth (A 0) := hd (A 0)
    have hB₀ : prev.portDepth (.inr (B 0)) = c.portDepth (B 0) := hd (B 0)
    rw [EntryOp.emit, Code.depth_append, hg, hA₀, hB₀]
    exact max_le hp ((Nat.add_le_add_right (max_le (hA 0) (hB 0)) 1).trans (le_max_right _ _))

private theorem zipFin_divisionFree (op : EntryOp) (c : Code X P) (n : ℕ) (A B : Fin n → P)
    (hc : c.DivisionFree) : (zipFin op c n A B).DivisionFree := by
  induction n with
  | zero => exact hc
  | succ n ih => cases op <;> simp [zipFin, EntryOp.emit, EntryOp.gate, Gate.DivisionFree, ih]

def zipMatrices [Fintype I] [Fintype J] (op : EntryOp) (c : Code X P) (A B : Matrix I J P) :
    Code X ((I × J) ⊕ P) :=
  let e := Fintype.equivFin (I × J)
  (zipFin op c (Fintype.card (I × J)) (fun i => A (e.symm i).1 (e.symm i).2)
    (fun i => B (e.symm i).1 (e.symm i).2)).view (Sum.map e id)

theorem zipMatrices_spec [Fintype I] [Fintype J] (op : EntryOp) (c : Code X P) (A B : Matrix I J P) :
    let f := zipMatrices op c A B
    (∀ input p, f.value input (.inr p) = c.value input p) ∧
      (∀ input i j, f.value input (.inl (i, j)) = op.evaluate (c.value input (A i j)) (c.value input (B i j))) ∧
      (∀ p, f.portDepth (.inr p) = c.portDepth p) ∧
      (∀ i j, f.portDepth (.inl (i, j)) = max (c.portDepth (A i j)) (c.portDepth (B i j)) + 1) ∧
      f.arithmeticCount = c.arithmeticCount + Fintype.card (I × J) := by
  let e := Fintype.equivFin (I × J)
  obtain ⟨hv, hn, hd, hnd, hc⟩ := zipFin_spec op c _ (fun i => A (e.symm i).1 (e.symm i).2)
    (fun i => B (e.symm i).1 (e.symm i).2)
  refine ⟨hv, ?_, hd, ?_, hc⟩
  · intro input i j
    change (zipFin op c _ (fun k => A (e.symm k).1 (e.symm k).2)
      (fun k => B (e.symm k).1 (e.symm k).2)).value input (.inl (e (i, j))) = _
    simpa only [Equiv.symm_apply_apply] using hn input (e (i, j))
  · intro i j
    change (zipFin op c _ (fun k => A (e.symm k).1 (e.symm k).2)
      (fun k => B (e.symm k).1 (e.symm k).2)).portDepth (.inl (e (i, j))) = _
    simpa only [Equiv.symm_apply_apply] using hnd (e (i, j))

@[simp] theorem zipMatrices_value_outer [Fintype I] [Fintype J] (op : EntryOp) (c : Code X P)
    (A B : Matrix I J P) (input : X → ℝ) (p : P) : (zipMatrices op c A B).value input (.inr p) = c.value input p :=
  (zipMatrices_spec op c A B).1 input p

@[simp] theorem zipMatrices_value_entry [Fintype I] [Fintype J] (op : EntryOp) (c : Code X P)
    (A B : Matrix I J P) (input : X → ℝ) (i : I) (j : J) :
    (zipMatrices op c A B).value input (.inl (i, j)) = op.evaluate (c.value input (A i j)) (c.value input (B i j)) :=
  (zipMatrices_spec op c A B).2.1 input i j

@[simp] theorem zipMatrices_depth_outer [Fintype I] [Fintype J] (op : EntryOp) (c : Code X P)
    (A B : Matrix I J P) (p : P) : (zipMatrices op c A B).portDepth (.inr p) = c.portDepth p :=
  (zipMatrices_spec op c A B).2.2.1 p

@[simp] theorem zipMatrices_depth_entry [Fintype I] [Fintype J] (op : EntryOp) (c : Code X P)
    (A B : Matrix I J P) (i : I) (j : J) :
    (zipMatrices op c A B).portDepth (.inl (i, j)) = max (c.portDepth (A i j)) (c.portDepth (B i j)) + 1 :=
  (zipMatrices_spec op c A B).2.2.2.1 i j

@[simp] theorem zipMatrices_work [Fintype I] [Fintype J] (op : EntryOp) (c : Code X P) (A B : Matrix I J P) :
    (zipMatrices op c A B).arithmeticCount = c.arithmeticCount + Fintype.card (I × J) :=
  (zipMatrices_spec op c A B).2.2.2.2

theorem zipMatrices_program_depth_le [Fintype I] [Fintype J] (op : EntryOp) (c : Code X P) (A B : Matrix I J P)
    (d : ℕ) (hA : ∀ i j, c.portDepth (A i j) ≤ d) (hB : ∀ i j, c.portDepth (B i j) ≤ d) :
    (zipMatrices op c A B).program.depth ≤ max c.program.depth (d + 1) :=
  zipFin_program_depth op c _ _ _ d (fun _ => hA _ _) (fun _ => hB _ _)

theorem zipMatrices_program_depth_le_add [Fintype I] [Fintype J] (op : EntryOp) (c : Code X P)
    (A B : Matrix I J P) : (zipMatrices op c A B).program.depth ≤ c.program.depth + 1 :=
  (zipMatrices_program_depth_le op c A B c.program.depth
    (fun i j => c.portDepth_le_depth (A i j)) (fun i j => c.portDepth_le_depth (B i j))).trans
      (max_le (Nat.le_add_right _ _) le_rfl)

theorem zipMatrices_divisionFree [Fintype I] [Fintype J] (op : EntryOp) (c : Code X P) (A B : Matrix I J P)
    (hc : c.DivisionFree) : (zipMatrices op c A B).DivisionFree := zipFin_divisionFree op c _ _ _ hc

end MatrixComplexity.DeltaRule
