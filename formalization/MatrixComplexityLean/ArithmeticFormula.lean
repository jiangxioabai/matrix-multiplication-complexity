import MatrixComplexityLean.ArithmeticInputCode

/-!
# Arithmetic formulas over named input wires

A family of finite arithmetic formulas can be appended to any shared
circuit. The compiler preserves the old values and counts operations
independently of the number of aliases and constant wires.
-/

namespace MatrixComplexity.ArithmeticFormula

open ArithmeticInputCode
open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
open scoped BigOperators

noncomputable section

universe u v w
variable {X : Type u} {I : Type v}

inductive Operation
  | add
  | sub
  | mul

def Operation.value (op : Operation) (a b : ℝ) : ℝ :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b

private def Operation.emit {R : Type w} (op : Operation) (c : Code X R) (a b : R) : Code X (Option R) :=
  match op with
  | .add => c.addWire a b
  | .sub => c.subWire a b
  | .mul => c.mulWire a b

@[simp] private theorem Operation.emit_value_old {R : Type w} (op : Operation) (c : Code X R)
    (a b r : R) (input : X → ℝ) : (op.emit c a b).value input (some r) = c.value input r := by
  cases op <;> rfl

@[simp] private theorem Operation.emit_value_new {R : Type w} (op : Operation) (c : Code X R)
    (a b : R) (input : X → ℝ) :
    (op.emit c a b).value input none = op.value (c.value input a) (c.value input b) := by
  cases op <;> simp [Operation.emit, Operation.value]

@[simp] private theorem Operation.emit_count {R : Type w} (op : Operation) (c : Code X R) (a b : R) :
    (op.emit c a b).arithmeticCount = c.arithmeticCount + 1 := by
  cases op <;> rfl

@[simp] private theorem Operation.emit_divisionFree {R : Type w} (op : Operation) (c : Code X R) (a b : R) :
    (op.emit c a b).DivisionFree ↔ c.DivisionFree := by
  cases op <;> simp [Operation.emit]

/-- An arithmetic formula whose leaves refer to existing wires. -/
inductive Formula (I : Type v)
  | scalar (c : ℝ)
  | read (i : I)
  | binary (op : Operation) (a b : Formula I)

def Formula.value (v : I → ℝ) : Formula I → ℝ
  | .scalar c => c
  | .read i => v i
  | .binary op a b => op.value (a.value v) (b.value v)

def Formula.operations : Formula I → ℕ
  | .scalar _ | .read _ => 0
  | .binary _ a b => a.operations + b.operations + 1

/-- Append a formula, returning its result and keeping all old ports. -/
def Formula.emit : Formula I → {R : Type w} → Code X R → (I → R) → Code X (Option R)
  | .scalar a, _, c, _ => c.constantWire a
  | .read i, _, c, wiring => c.view (fun | none => wiring i | some p => p)
  | .binary op a b, _, c, wiring =>
    let l := a.emit c wiring
    let r := b.emit l (fun i => some (wiring i))
    (op.emit r (some none) none).view (fun | none => none | some p => some (some (some p)))

@[simp] theorem Formula.emit_value_old (f : Formula I) :
    ∀ {R : Type w} (c : Code X R) (read : I → R) (input : X → ℝ) (r : R),
      (f.emit c read).value input (some r) = c.value input r := by
  induction f with
  | scalar a => intro R c read input r; simp [Formula.emit]
  | read i => intro R c read input r; rfl
  | binary op a b ha hb => intro R c read input r; simp [Formula.emit, ha, hb]

@[simp] theorem Formula.emit_value_new (f : Formula I) :
    ∀ {R : Type w} (c : Code X R) (read : I → R) (input : X → ℝ),
      (f.emit c read).value input none = f.value (fun i => c.value input (read i)) := by
  induction f with
  | scalar a => intro R c read input; simp [Formula.emit, Formula.value]
  | read i => intro R c read input; rfl
  | binary op a b ha hb => intro R c read input; simp [Formula.emit, Formula.value, ha, hb]

@[simp] theorem Formula.emit_count (f : Formula I) :
    ∀ {R : Type w} (c : Code X R) (read : I → R),
      (f.emit c read).arithmeticCount = c.arithmeticCount + f.operations := by
  induction f with
  | scalar a => intro R c read; simp [Formula.emit, Formula.operations, Code.constantWire, Gate.arithmeticCost]
  | read i => intro R c read; simp [Formula.emit, Formula.operations]
  | binary op a b ha hb => intro R c read; simp [Formula.emit, Formula.operations, ha, hb, Nat.add_assoc]

@[simp] theorem Formula.emit_divisionFree (f : Formula I) :
    ∀ {R : Type w} (c : Code X R) (read : I → R), (f.emit c read).DivisionFree ↔ c.DivisionFree := by
  induction f with
  | scalar a => intro R c read; simp [Formula.emit]
  | read i => intro R c read; simp [Formula.emit]
  | binary op a b ha hb => intro R c read; simp [Formula.emit, ha, hb]

def emitFamily {R : Type w} (c : Code X R) (read : I → R) :
    (n : ℕ) → (Fin n → Formula I) → Code X (Fin n ⊕ R)
  | 0, _ => c.view (Sum.elim Fin.elim0 id)
  | n + 1, f =>
    let old := emitFamily c read n (fun i => f i.succ)
    let next := (f 0).emit old (Sum.inr ∘ read)
    next.view (Sum.elim (Fin.cases none (fun i => some (.inl i))) (some ∘ Sum.inr))

theorem emitFamily_spec {R : Type w} (c : Code X R) (read : I → R) (n : ℕ) (f : Fin n → Formula I) :
    let d := emitFamily c read n f
    (∀ input r, d.value input (.inr r) = c.value input r) ∧
    (∀ input j, d.value input (.inl j) = (f j).value (fun i => c.value input (read i))) ∧
    d.arithmeticCount = c.arithmeticCount + ∑ j, (f j).operations ∧
    (d.DivisionFree ↔ c.DivisionFree) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => rfl, fun _ j => Fin.elim0 j, ?_, ?_⟩ <;> simp [emitFamily]
  | succ n ih =>
    obtain ⟨hold, hnew, hcount, hfree⟩ := ih (fun j => f j.succ)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro input r
      simp [emitFamily, hold]
    · intro input j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [emitFamily, Function.comp_def, hold]
      · simpa [emitFamily] using hnew input k
    · simp [emitFamily, hcount, Fin.sum_univ_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    · simp [emitFamily, hfree]

def Formula.sumRange (f : ℕ → Formula I) : ℕ → Formula I
  | 0 => .scalar 0
  | n + 1 => .binary .add (sumRange f n) (f n)

@[simp] theorem Formula.sumRange_value (f : ℕ → Formula I) (v : I → ℝ) (n : ℕ) :
    (Formula.sumRange f n).value v = ∑ i ∈ Finset.range n, (f i).value v := by
  induction n with
  | zero => simp [Formula.sumRange, Formula.value]
  | succ n ih => simp [Formula.sumRange, Formula.value, Operation.value, ih, Finset.sum_range_succ]

theorem Formula.sumRange_operations (f : ℕ → Formula I) (n : ℕ) :
    (Formula.sumRange f n).operations = n + ∑ i ∈ Finset.range n, (f i).operations := by
  induction n with
  | zero => simp [Formula.sumRange, Formula.operations]
  | succ n ih =>
    simp only [Formula.sumRange, Formula.operations, ih, Finset.sum_range_succ]
    omega

end

end MatrixComplexity.ArithmeticFormula
