import MatrixComplexityLean.ArithmeticCircuitInlining
import MatrixComplexityLean.ArithmeticCircuitLinearForms

/-!
# Division-free arithmetic circuits

Only inputs, constants, addition, subtraction, and multiplication are
allowed. The condition is syntactic and is independent of the input and
the circuit's real-valued evaluation.
-/

namespace MatrixComplexity.MatrixProductVerification.AnalyticRank

variable {X : Type*}

/-- The gate belongs to the division-free arithmetic model. -/
def Gate.DivisionFree {n : ℕ} : Gate X n → Prop
  | .unary _ _ => False
  | .binary op _ _ => op = Binary.mul
  | _ => True

/-- Every instruction of the program is division-free. -/
def Program.DivisionFree {n : ℕ} : Program X n → Prop
  | .empty => True
  | .push prev gate => prev.DivisionFree ∧ gate.DivisionFree

@[simp] theorem Program.divisionFree_empty : (Program.empty (X := X)).DivisionFree := trivial

@[simp] theorem Program.divisionFree_push {n : ℕ} (P : Program X n) (g : Gate X n) :
    (P.push g).DivisionFree ↔ P.DivisionFree ∧ g.DivisionFree := Iff.rfl

theorem Program.standardRegularAt_of_divisionFree {n : ℕ} (P : Program X n)
    (h : P.DivisionFree) (input : X → ℝ) : P.StandardRegularAt input := by
  induction P with
  | empty => trivial
  | push prev g ih =>
    refine ⟨ih h.1, ?_⟩
    cases g
    case unary op a => exact False.elim h.2
    case binary op a b => exact Or.inl h.2
    all_goals trivial

@[simp] theorem Program.divisionFree_renameInputs {Y : Type*} {n : ℕ} (P : Program X n)
    (rename : X → Y) : (P.renameInputs rename).DivisionFree ↔ P.DivisionFree := by
  induction P with
  | empty => simp [Program.renameInputs]
  | push prev g ih =>
    cases g <;> simp [Program.renameInputs, Gate.renameInputs, Gate.DivisionFree, ih]

end MatrixComplexity.MatrixProductVerification.AnalyticRank

namespace MatrixComplexity.MatrixProductVerification.ReverseCompiler

open AnalyticRank

variable {X R S : Type*}

def Code.DivisionFree (c : Code X R) : Prop := c.program.DivisionFree

@[simp] theorem Code.divisionFree_ofProgram {n : ℕ} (P : Program X n) :
    (Code.ofProgram P).DivisionFree ↔ P.DivisionFree := Iff.rfl

@[simp] theorem Code.divisionFree_view (c : Code X R) (f : S → R) :
    (c.view f).DivisionFree ↔ c.DivisionFree := Iff.rfl

@[simp] theorem Code.divisionFree_append (c : Code X R) (g : Gate X c.length) :
    (c.append g).DivisionFree ↔ c.DivisionFree ∧ g.DivisionFree := Iff.rfl

@[simp] theorem Code.divisionFree_constantWire (c : Code X R) (v : ℝ) :
    (c.constantWire v).DivisionFree ↔ c.DivisionFree := by
  simp [Code.constantWire, Gate.DivisionFree]

@[simp] theorem Code.divisionFree_addWire (c : Code X R) (a b : R) :
    (c.addWire a b).DivisionFree ↔ c.DivisionFree := by
  simp [Code.addWire, Gate.DivisionFree]

@[simp] theorem Code.divisionFree_subWire (c : Code X R) (a b : R) :
    (c.subWire a b).DivisionFree ↔ c.DivisionFree := by
  simp [Code.subWire, Gate.DivisionFree]

@[simp] theorem Code.divisionFree_mulWire (c : Code X R) (a b : R) :
    (c.mulWire a b).DivisionFree ↔ c.DivisionFree := by
  simp [Code.mulWire, Gate.DivisionFree]

/-- Inlining introduces precisely the arithmetic instructions of the inner
program and keeps those of the outer program. Input aliases are free. -/
theorem Code.inlineProgram_divisionFree (outer : Code X R) {n : ℕ} (inner : Program R n) :
    (outer.inlineProgram inner).DivisionFree ↔ outer.DivisionFree ∧ inner.DivisionFree := by
  induction inner with
  | empty => simp [Code.inlineProgram]
  | push prev g ih =>
    cases g with
    | input r =>
      change (outer.inlineProgram prev).DivisionFree ↔
        outer.DivisionFree ∧ (prev.DivisionFree ∧ True)
      simpa only [and_true] using ih
    | constant a =>
      change ((outer.inlineProgram prev).DivisionFree ∧ True) ↔
        outer.DivisionFree ∧ (prev.DivisionFree ∧ True)
      simpa only [and_true] using ih
    | add a b =>
      change ((outer.inlineProgram prev).DivisionFree ∧ True) ↔
        outer.DivisionFree ∧ (prev.DivisionFree ∧ True)
      simpa only [and_true] using ih
    | sub a b =>
      change ((outer.inlineProgram prev).DivisionFree ∧ True) ↔
        outer.DivisionFree ∧ (prev.DivisionFree ∧ True)
      simpa only [and_true] using ih
    | unary op a =>
      change ((outer.inlineProgram prev).DivisionFree ∧ False) ↔
        outer.DivisionFree ∧ (prev.DivisionFree ∧ False)
      simp
    | binary op a b =>
      change ((outer.inlineProgram prev).DivisionFree ∧ op = Binary.mul) ↔
        outer.DivisionFree ∧ (prev.DivisionFree ∧ op = Binary.mul)
      rw [ih, and_assoc]

end MatrixComplexity.MatrixProductVerification.ReverseCompiler

namespace MatrixComplexity.ArithmeticCircuitDepth

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler

universe u v w

variable {X : Type u} {I : Type v}

@[simp] theorem SumTree.compile_divisionFree (t : SumTree I) :
    ∀ {R : Type w} (c : Code X R) (read : I → R),
      (t.compile c read).DivisionFree ↔ c.DivisionFree := by
  induction t with
  | leaf i => intro R c read; rfl
  | branch l r hl hr =>
    intro R c read
    simp [SumTree.compile, hl, hr]

@[simp] theorem SumTree.compileFin_divisionFree {n : ℕ} {R : Type w}
    (c : Code X R) (read : Fin n → R) (zero : R) :
    (SumTree.compileFin c read zero).DivisionFree ↔ c.DivisionFree := by
  simp [SumTree.compileFin]

/-- A weighted form only adds constants, products, and sums. -/
@[simp] theorem compileForm_divisionFree {n : ℕ} {R : Type w}
    (c : Code X R) (read : Fin n → R) (weight : Fin n → ℝ) :
    (compileForm c read weight).DivisionFree ↔ c.DivisionFree := by
  induction n with
  | zero =>
    simp only [compileForm, Code.divisionFree_view, SumTree.compileFin_divisionFree,
      Code.divisionFree_constantWire]
    all_goals rfl
  | succ n ih =>
    have hprev := ih (fun i => read i.succ) (fun i => weight i.succ)
    simp only [compileForm, Code.divisionFree_view, SumTree.compileFin_divisionFree,
      Code.divisionFree_constantWire] at hprev ⊢
    constructor
    · intro h
      exact hprev.mp h.1.1
    · intro h
      exact ⟨⟨hprev.mpr h, trivial⟩, rfl⟩

/-- Emitting any number of linear forms preserves division-freeness. -/
@[simp] theorem compileForms_divisionFree {n k : ℕ} {R : Type w}
    (c : Code X R) (read : Fin n → R) (weights : Fin k → Fin n → ℝ) :
    (compileForms c read weights).DivisionFree ↔ c.DivisionFree := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let previous := compileForms c read (fun i => weights i.succ)
    change (compileForm previous (Sum.inr ∘ read) (weights 0)).DivisionFree ↔ c.DivisionFree
    rw [compileForm_divisionFree]
    exact ih _

@[simp] theorem compileFormsOn_divisionFree {n k : ℕ} {R : Type w}
    (c : Code X R) (read : Fin k → Fin n → R) (weights : Fin k → Fin n → ℝ) :
    (compileFormsOn c read weights).DivisionFree ↔ c.DivisionFree := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let previous := compileFormsOn c (fun j => read j.succ) (fun j => weights j.succ)
    change (compileForm previous (Sum.inr ∘ read 0) (weights 0)).DivisionFree ↔ c.DivisionFree
    rw [compileForm_divisionFree]
    exact ih _ _

end MatrixComplexity.ArithmeticCircuitDepth
