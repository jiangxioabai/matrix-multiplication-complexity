import MatrixComplexityLean.VerificationAnalyticRank
import MatrixComplexityLean.VerificationReverseChain

/-!
# Scalar instruction blocks for reverse differentiation

A code view assigns an existing scalar register to each named port. Appending
instructions preserves old ports. Changing the names or order of ports is
wiring and emits no operations.
-/

noncomputable section

namespace MatrixComplexity.MatrixProductVerification.AnalyticRank

variable {X : Type*}

/-- Input and constant loads are free in the arithmetic cost. -/
def Gate.arithmeticCost {n : ℕ} : Gate X n → ℕ
  | .constant _ | .input _ => 0
  | _ => 1

def Program.arithmeticCount {n : ℕ} : Program X n → ℕ
  | .empty => 0
  | .push prev gate => prev.arithmeticCount + gate.arithmeticCost

end MatrixComplexity.MatrixProductVerification.AnalyticRank

namespace MatrixComplexity.MatrixProductVerification.ReverseCompiler

open AnalyticRank

variable {X R S : Type*}

/-- A scalar program together with named views of its existing registers. -/
structure Code (X R : Type*) where
  length : ℕ
  program : Program X length
  port : R → Fin length

def Code.ofProgram {n : ℕ} (P : Program X n) : Code X (Fin n) :=
  ⟨n, P, id⟩

def Code.value (c : Code X R) (input : X → ℝ) (r : R) : ℝ :=
  c.program.eval input (c.port r)

def Code.nonlinearCount (c : Code X R) : ℕ := c.program.nonlinearCount
def Code.arithmeticCount (c : Code X R) : ℕ := c.program.arithmeticCount

@[simp] theorem Code.value_ofProgram {n : ℕ} (P : Program X n) (input : X → ℝ) (i : Fin n) :
    (Code.ofProgram P).value input i = P.eval input i := rfl

@[simp] theorem Code.nonlinearCount_ofProgram {n : ℕ} (P : Program X n) :
    (Code.ofProgram P).nonlinearCount = P.nonlinearCount := rfl

/-- Rewire the view without emitting a scalar operation. -/
def Code.view (c : Code X R) (f : S → R) : Code X S :=
  ⟨c.length, c.program, c.port ∘ f⟩

@[simp] theorem Code.value_view (c : Code X R) (f : S → R)
    (input : X → ℝ) (s : S) : (c.view f).value input s = c.value input (f s) := rfl

@[simp] theorem Code.nonlinearCount_view (c : Code X R) (f : S → R) :
    (c.view f).nonlinearCount = c.nonlinearCount := rfl

@[simp] theorem Code.arithmeticCount_view (c : Code X R) (f : S → R) :
    (c.view f).arithmeticCount = c.arithmeticCount := rfl

/-- Append one gate. Its output is the new port; all old ports are lifted. -/
def Code.append (c : Code X R) (g : Gate X c.length) : Code X (Option R) :=
  ⟨c.length + 1, .push c.program g, fun
    | none => 0
    | some r => (c.port r).succ⟩

@[simp] theorem Code.value_append_old (c : Code X R) (g : Gate X c.length)
    (input : X → ℝ) (r : R) :
    (c.append g).value input (some r) = c.value input r := by
  simp only [Code.value, Code.append, Program.eval, Program.runWith, Fin.cons_succ]

theorem Code.value_append_new (c : Code X R) (g : Gate X c.length) (input : X → ℝ) :
    (c.append g).value input none =
      g.runWith id input (· + ·) (· - ·) Unary.value Binary.value (c.program.eval input) := by
  simp only [Code.value, Code.append, Program.eval, Program.runWith, Fin.cons_zero]

@[simp] theorem Code.nonlinearCount_append (c : Code X R) (g : Gate X c.length) :
    (c.append g).nonlinearCount = c.nonlinearCount + g.nonlinearCost := rfl

@[simp] theorem Code.arithmeticCount_append (c : Code X R) (g : Gate X c.length) :
    (c.append g).arithmeticCount = c.arithmeticCount + g.arithmeticCost := rfl

def Code.constantWire (c : Code X R) (v : ℝ) : Code X (Option R) :=
  c.append (.constant v)

def Code.addWire (c : Code X R) (a b : R) : Code X (Option R) :=
  c.append (.add (c.port a) (c.port b))

def Code.subWire (c : Code X R) (a b : R) : Code X (Option R) :=
  c.append (.sub (c.port a) (c.port b))

def Code.mulWire (c : Code X R) (a b : R) : Code X (Option R) :=
  c.append (.binary Binary.mul (c.port a) (c.port b))

def Code.divWire (c : Code X R) (a b : R) : Code X (Option R) :=
  c.append (.binary Binary.div (c.port a) (c.port b))

@[simp] theorem Code.value_constantWire_new (c : Code X R) (v : ℝ) (input : X → ℝ) :
    (c.constantWire v).value input none = v := by
  simp only [Code.constantWire, Code.value_append_new, Gate.runWith, id_eq]

@[simp] theorem Code.value_addWire_new (c : Code X R) (a b : R) (input : X → ℝ) :
    (c.addWire a b).value input none = c.value input a + c.value input b := by
  rw [Code.addWire, Code.value_append_new] <;> rfl

@[simp] theorem Code.value_subWire_new (c : Code X R) (a b : R) (input : X → ℝ) :
    (c.subWire a b).value input none = c.value input a - c.value input b := by
  rw [Code.subWire, Code.value_append_new] <;> rfl

@[simp] theorem Code.value_mulWire_new (c : Code X R) (a b : R) (input : X → ℝ) :
    (c.mulWire a b).value input none = c.value input a * c.value input b := by
  rw [Code.mulWire, Code.value_append_new] <;> rfl

@[simp] theorem Code.value_divWire_new (c : Code X R) (a b : R) (input : X → ℝ) :
    (c.divWire a b).value input none = c.value input a / c.value input b := by
  rw [Code.divWire, Code.value_append_new] <;> rfl

@[simp] theorem Code.value_constantWire_old (c : Code X R) (v : ℝ)
    (input : X → ℝ) (r : R) : (c.constantWire v).value input (some r) = c.value input r :=
  c.value_append_old _ input r

@[simp] theorem Code.value_addWire_old (c : Code X R) (a b : R) (input : X → ℝ) (r : R) :
    (c.addWire a b).value input (some r) = c.value input r :=
  c.value_append_old _ input r

@[simp] theorem Code.value_subWire_old (c : Code X R) (a b : R) (input : X → ℝ) (r : R) :
    (c.subWire a b).value input (some r) = c.value input r :=
  c.value_append_old _ input r

@[simp] theorem Code.value_mulWire_old (c : Code X R) (a b : R) (input : X → ℝ) (r : R) :
    (c.mulWire a b).value input (some r) = c.value input r :=
  c.value_append_old _ input r

@[simp] theorem Code.value_divWire_old (c : Code X R) (a b : R) (input : X → ℝ) (r : R) :
    (c.divWire a b).value input (some r) = c.value input r :=
  c.value_append_old _ input r

/-- Name the first and second emitted outputs, retaining the previous ports. -/
def Code.twoView (c : Code X (Option (Option R))) : Code X (Fin 2 ⊕ R) :=
  c.view (fun
    | .inl i => Fin.cases (some none) (fun _ => none) i
    | .inr r => some (some r))

@[simp] theorem Code.value_twoView_first (c : Code X (Option (Option R))) (input : X → ℝ) :
    c.twoView.value input (.inl 0) = c.value input (some none) := rfl

@[simp] theorem Code.value_twoView_second (c : Code X (Option (Option R))) (input : X → ℝ) :
    c.twoView.value input (.inl 1) = c.value input none := rfl

@[simp] theorem Code.value_twoView_old (c : Code X (Option (Option R)))
    (input : X → ℝ) (r : R) :
    c.twoView.value input (.inr r) = c.value input (some (some r)) := rfl

def Code.reverseAdd (c : Code X R) (δ : R) : Code X (Fin 2 ⊕ R) :=
  c.view (fun
    | .inl _ => δ
    | .inr r => r)

def Code.reverseMul (c : Code X R) (δ a b : R) : Code X (Fin 2 ⊕ R) :=
  ((c.mulWire δ b).mulWire (some δ) (some a)).twoView

/-- Reuse the forward quotient. The first output is the division of the
adjoint by the denominator. The second is its product with the cached
quotient, which is subtracted in the adjoint update. -/
def Code.reverseDiv (c : Code X R) (δ b quotient : R) : Code X (Fin 2 ⊕ R) :=
  ((c.divWire δ b).mulWire none (some quotient)).twoView

/-- Reuse the forward exponential value. -/
def Code.reverseExp (c : Code X R) (δ expValue : R) : Code X (Option R) :=
  c.mulWire δ expValue

def Code.reverseLog (c : Code X R) (δ a : R) : Code X (Option R) :=
  c.divWire δ a

theorem Code.reverseAdd_values (c : Code X R) (δ : R) (input : X → ℝ) :
    (∀ i : Fin 2, (c.reverseAdd δ).value input (.inl i) = c.value input δ) ∧
      ∀ r, (c.reverseAdd δ).value input (.inr r) = c.value input r := by
  simp [Code.reverseAdd]

theorem Code.reverseMul_values (c : Code X R) (δ a b : R) (input : X → ℝ) :
    (c.reverseMul δ a b).value input (.inl 0) = c.value input δ * c.value input b ∧
    (c.reverseMul δ a b).value input (.inl 1) = c.value input δ * c.value input a ∧
      ∀ r, (c.reverseMul δ a b).value input (.inr r) = c.value input r := by
  simp [Code.reverseMul]

theorem Code.reverseDiv_values (c : Code X R) (δ b quotient : R) (input : X → ℝ) :
    (c.reverseDiv δ b quotient).value input (.inl 0) = c.value input δ / c.value input b ∧
    (c.reverseDiv δ b quotient).value input (.inl 1) =
      (c.value input δ / c.value input b) * c.value input quotient ∧
      ∀ r, (c.reverseDiv δ b quotient).value input (.inr r) = c.value input r := by
  simp [Code.reverseDiv]

theorem Code.reverseExp_values (c : Code X R) (δ expValue : R) (input : X → ℝ) :
    (c.reverseExp δ expValue).value input none = c.value input δ * c.value input expValue ∧
      ∀ r, (c.reverseExp δ expValue).value input (some r) = c.value input r := by
  simp [Code.reverseExp]

theorem Code.reverseLog_values (c : Code X R) (δ a : R) (input : X → ℝ) :
    (c.reverseLog δ a).value input none = c.value input δ / c.value input a ∧
      ∀ r, (c.reverseLog δ a).value input (some r) = c.value input r := by
  simp [Code.reverseLog]

theorem Code.reverseAdd_cost (c : Code X R) (δ : R) :
    (c.reverseAdd δ).nonlinearCount = c.nonlinearCount ∧
      (c.reverseAdd δ).arithmeticCount = c.arithmeticCount := by
  simp [Code.reverseAdd]

theorem Code.reverseMul_cost (c : Code X R) (δ a b : R) :
    (c.reverseMul δ a b).nonlinearCount = c.nonlinearCount + 2 ∧
      (c.reverseMul δ a b).arithmeticCount = c.arithmeticCount + 2 := by
  simp [Code.reverseMul, Code.twoView, Code.mulWire, Gate.nonlinearCost, Gate.arithmeticCost,
    Nat.add_assoc]

theorem Code.reverseDiv_cost (c : Code X R) (δ b quotient : R) :
    (c.reverseDiv δ b quotient).nonlinearCount = c.nonlinearCount + 2 ∧
      (c.reverseDiv δ b quotient).arithmeticCount = c.arithmeticCount + 2 := by
  simp [Code.reverseDiv, Code.twoView, Code.mulWire, Code.divWire, Gate.nonlinearCost,
    Gate.arithmeticCost, Nat.add_assoc]

theorem Code.reverseExp_cost (c : Code X R) (δ expValue : R) :
    (c.reverseExp δ expValue).nonlinearCount = c.nonlinearCount + 1 ∧
      (c.reverseExp δ expValue).arithmeticCount = c.arithmeticCount + 1 := by
  simp [Code.reverseExp, Code.mulWire, Gate.nonlinearCost, Gate.arithmeticCost]

theorem Code.reverseLog_cost (c : Code X R) (δ a : R) :
    (c.reverseLog δ a).nonlinearCount = c.nonlinearCount + 1 ∧
      (c.reverseLog δ a).arithmeticCount = c.arithmeticCount + 1 := by
  simp [Code.reverseLog, Code.divWire, Gate.nonlinearCost, Gate.arithmeticCost]

section Accumulation

variable {I : Type*} [DecidableEq I]

/-- Add or subtract one scalar contribution from one adjoint. Only one
arithmetic operation is emitted, even when many ports share a register. -/
def Code.adjust (c : Code X R) (w : I → R) (i : I) (δ : R)
    (subtract : Bool) : Code X (I ⊕ R) :=
  let next := if subtract then c.subWire (w i) δ else c.addWire (w i) δ
  next.view (fun
    | .inl j => if j = i then none else some (w j)
    | .inr r => some r)

@[simp] theorem Code.value_adjust_weight (c : Code X R) (w : I → R) (i : I)
    (δ : R) (subtract : Bool) (input : X → ℝ) (j : I) :
    (c.adjust w i δ subtract).value input (.inl j) =
      ReverseChain.accumulate (fun j => c.value input (w j)) i
        (if subtract then -c.value input δ else c.value input δ) j := by
  cases subtract <;> by_cases h : j = i <;>
    simp [Code.adjust, ReverseChain.accumulate, h, sub_eq_add_neg]

@[simp] theorem Code.value_adjust_old (c : Code X R) (w : I → R) (i : I)
    (δ : R) (subtract : Bool) (input : X → ℝ) (r : R) :
    (c.adjust w i δ subtract).value input (.inr r) = c.value input r := by
  cases subtract <;> simp [Code.adjust]

@[simp] theorem Code.nonlinearCount_adjust (c : Code X R) (w : I → R)
    (i : I) (δ : R) (subtract : Bool) :
    (c.adjust w i δ subtract).nonlinearCount = c.nonlinearCount := by
  cases subtract <;> simp [Code.adjust, Code.addWire, Code.subWire, Gate.nonlinearCost]

@[simp] theorem Code.arithmeticCount_adjust (c : Code X R) (w : I → R)
    (i : I) (δ : R) (subtract : Bool) :
    (c.adjust w i δ subtract).arithmeticCount = c.arithmeticCount + 1 := by
  cases subtract <;> simp [Code.adjust, Code.addWire, Code.subWire, Gate.arithmeticCost]

end Accumulation

/-- Initialize all adjoints by sharing one zero constant. -/
def Code.zeroAdjoints (c : Code X R) (I : Type*) : Code X (I ⊕ R) :=
  (c.constantWire 0).view (fun
    | .inl _ => none
    | .inr r => some r)

@[simp] theorem Code.nonlinearCount_zeroAdjoints (c : Code X R) (I : Type*) :
    (c.zeroAdjoints I).nonlinearCount = c.nonlinearCount := by
  simp [Code.zeroAdjoints, Code.constantWire, Gate.nonlinearCost]

/-- Emit one residual subtraction and two adjoint updates for each equality
test. The positive and negative residual seeds do not require a square. -/
def Code.seedAdjoints {n : ℕ} (c : Code X R) (primal : Fin n → R) :
    List (Fin n × Fin n) → Code X (Fin n ⊕ R)
  | [] => c.zeroAdjoints (Fin n)
  | e :: rest =>
    let previous := c.seedAdjoints primal rest
    let residual := previous.subWire (.inr (primal e.1)) (.inr (primal e.2))
    let plus := residual.adjust (fun i => some (.inl i)) e.1 none false
    let minus := plus.adjust Sum.inl e.2 (.inr none) true
    minus.view (fun
      | .inl i => .inl i
      | .inr r => .inr (.inr (some (.inr r))))

theorem Code.seedAdjoints_values {n : ℕ} (c : Code X R) (primal : Fin n → R)
    (tests : List (Fin n × Fin n)) (input : X → ℝ) :
    (∀ i, (c.seedAdjoints primal tests).value input (.inl i) =
      ReverseChain.seed (fun j => c.value input (primal j)) tests i) ∧
      ∀ r, (c.seedAdjoints primal tests).value input (.inr r) = c.value input r := by
  induction tests with
  | nil => simp [Code.seedAdjoints, Code.zeroAdjoints, ReverseChain.seed]
  | cons e rest ih =>
    constructor
    · intro i
      simp [Code.seedAdjoints, ReverseChain.seed, ih.1, ih.2]
    · intro r
      simp [Code.seedAdjoints, ih.2]

theorem Code.seedAdjoints_cost {n : ℕ} (c : Code X R) (primal : Fin n → R)
    (tests : List (Fin n × Fin n)) :
    (c.seedAdjoints primal tests).nonlinearCount = c.nonlinearCount ∧
      (c.seedAdjoints primal tests).arithmeticCount =
        c.arithmeticCount + 3 * tests.length := by
  induction tests with
  | nil => simp [Code.seedAdjoints, Code.zeroAdjoints, Code.constantWire,
      Gate.nonlinearCost, Gate.arithmeticCost]
  | cons e rest ih =>
    constructor
    · simp [Code.seedAdjoints, Code.subWire, Gate.nonlinearCost, ih.1]
    · simp [Code.seedAdjoints, Code.subWire, Gate.arithmeticCost, ih.2] <;> omega

/-! ## Composing the reverse blocks -/

/-- A gate of the standard model, with its operation explicit. -/
inductive Instruction (X : Type*) (n : ℕ)
  | constant (c : ℝ)
  | input (x : X)
  | add (a b : Fin n)
  | sub (a b : Fin n)
  | mul (a b : Fin n)
  | div (a b : Fin n)
  | exp (a : Fin n)
  | log (a : Fin n)

def Instruction.toGate {n : ℕ} : Instruction X n → Gate X n
  | .constant c => .constant c
  | .input x => .input x
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .mul a b => .binary Binary.mul a b
  | .div a b => .binary Binary.div a b
  | .exp a => .unary Unary.exp a
  | .log a => .unary Unary.log a

/-- A source program restricted to the standard arithmetic gates. -/
inductive Source (X : Type*) : ℕ → Type _
  | empty : Source X 0
  | push {n : ℕ} (prev : Source X n) (gate : Instruction X n) : Source X (n + 1)

def Source.toProgram {n : ℕ} : Source X n → Program X n
  | .empty => .empty
  | .push prev gate => .push prev.toProgram gate.toGate

/-- An instruction in the reverse schedule refers to the fixed indices of
the entire forward program. -/
inductive ReverseStep (X I : Type*)
  | drop
  | input (out : I) (x : X)
  | add (out a b : I)
  | sub (out a b : I)
  | mul (out a b : I)
  | div (out a b : I)
  | exp (out a : I)
  | log (out a : I)

variable {I J : Type*}

def ReverseStep.reindex (f : I → J) : ReverseStep X I → ReverseStep X J
  | .drop => .drop
  | .input out x => .input (f out) x
  | .add out a b => .add (f out) (f a) (f b)
  | .sub out a b => .sub (f out) (f a) (f b)
  | .mul out a b => .mul (f out) (f a) (f b)
  | .div out a b => .div (f out) (f a) (f b)
  | .exp out a => .exp (f out) (f a)
  | .log out a => .log (f out) (f a)

def ReverseStep.nonlinearCost : ReverseStep X I → ℕ
  | .mul .. | .div .. => 2
  | .exp .. | .log .. => 1
  | _ => 0

@[simp] theorem ReverseStep.nonlinearCost_reindex (r : ReverseStep X I) (f : I → J) :
    (r.reindex f).nonlinearCost = r.nonlinearCost := by
  cases r <;> rfl

def Instruction.reverseStep {n : ℕ} (out : I) (old : Fin n → I) :
    Instruction X n → ReverseStep X I
  | .constant _ => .drop
  | .input x => .input out x
  | .add a b => .add out (old a) (old b)
  | .sub a b => .sub out (old a) (old b)
  | .mul a b => .mul out (old a) (old b)
  | .div a b => .div out (old a) (old b)
  | .exp a => .exp out (old a)
  | .log a => .log out (old a)

theorem Instruction.reverseStep_cost_le {n : ℕ} (g : Instruction X n) (out : I)
    (old : Fin n → I) :
    (g.reverseStep out old).nonlinearCost ≤ 2 * g.toGate.nonlinearCost := by
  cases g <;> simp only [Instruction.reverseStep, Instruction.toGate,
    ReverseStep.nonlinearCost, Gate.nonlinearCost] <;> decide

def Source.reverseSchedule {n : ℕ} : Source X n → List (ReverseStep X (Fin n))
  | .empty => []
  | .push prev gate => gate.reverseStep 0 Fin.succ ::
    prev.reverseSchedule.map (ReverseStep.reindex Fin.succ)

theorem Source.reverseSchedule_cost {n : ℕ} (P : Source X n) :
    (P.reverseSchedule.map ReverseStep.nonlinearCost).sum ≤ 2 * P.toProgram.nonlinearCount := by
  induction P with
  | empty => simp [Source.reverseSchedule, Source.toProgram, Program.nonlinearCount]
  | @push n prev gate ih =>
    have hg := gate.reverseStep_cost_le (0 : Fin (n + 1)) Fin.succ
    simp only [Source.reverseSchedule, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def, ReverseStep.nonlinearCost_reindex, Source.toProgram,
      Program.nonlinearCount]
    change (gate.reverseStep 0 Fin.succ).nonlinearCost +
        (prev.reverseSchedule.map ReverseStep.nonlinearCost).sum ≤
      2 * (prev.toProgram.nonlinearCount + gate.toGate.nonlinearCost)
    omega

/-- Add or subtract a contribution at the selected port. -/
def Code.adjustAtPort (c : Code X R) (dest delta : R) (subtract : Bool) : Code X R := by
  classical
  exact (c.adjust id dest delta subtract).view Sum.inl

@[simp] theorem Code.nonlinearCount_adjustAtPort (c : Code X R) (dest delta : R)
    (subtract : Bool) :
    (c.adjustAtPort dest delta subtract).nonlinearCount = c.nonlinearCount := by
  simp [Code.adjustAtPort]

@[simp] theorem Code.arithmeticCount_adjustAtPort (c : Code X R) (dest delta : R)
    (subtract : Bool) :
    (c.adjustAtPort dest delta subtract).arithmeticCount = c.arithmeticCount + 1 := by
  simp [Code.adjustAtPort]

/-- Add the first contribution and update the second adjoint with the
chosen sign. Both updates execute when the destinations coincide. -/
def Code.finishBinary (c : Code X (Fin 2 ⊕ R)) (a b : R)
    (subtractSecond : Bool) : Code X R :=
  ((c.adjustAtPort (.inr a) (.inl 0) false).adjustAtPort
    (.inr b) (.inl 1) subtractSecond).view Sum.inr

def Code.finishUnary (c : Code X (Option R)) (a : R) : Code X R :=
  (c.adjustAtPort (some a) none false).view some

/-- Register adjoints, input adjoints, and immutable ports for the original
code, in that order. -/
abbrev ReversePorts (X I R : Type*) := I ⊕ (X ⊕ R)

def Code.emitStep (c : Code X (ReversePorts X I R)) (primal : I → R) :
    ReverseStep X I → Code X (ReversePorts X I R)
  | .drop => c
  | .input out x => c.adjustAtPort (.inr (.inl x)) (.inl out) false
  | .add out a b => (c.reverseAdd (.inl out)).finishBinary (.inl a) (.inl b) false
  | .sub out a b => (c.reverseAdd (.inl out)).finishBinary (.inl a) (.inl b) true
  | .mul out a b =>
    (c.reverseMul (.inl out) (.inr (.inr (primal a))) (.inr (.inr (primal b)))).finishBinary
      (.inl a) (.inl b) false
  | .div out a b =>
    (c.reverseDiv (.inl out) (.inr (.inr (primal b))) (.inr (.inr (primal out)))).finishBinary
      (.inl a) (.inl b) true
  | .exp out a =>
    (c.reverseExp (.inl out) (.inr (.inr (primal out)))).finishUnary (.inl a)
  | .log out a =>
    (c.reverseLog (.inl out) (.inr (.inr (primal a)))).finishUnary (.inl a)

theorem Code.nonlinearCount_emitStep (c : Code X (ReversePorts X I R)) (primal : I → R)
    (step : ReverseStep X I) :
    (c.emitStep primal step).nonlinearCount = c.nonlinearCount + step.nonlinearCost := by
  cases step <;> simp [Code.emitStep, Code.finishBinary, Code.finishUnary,
    ReverseStep.nonlinearCost, Code.reverseAdd, Code.reverseMul, Code.reverseDiv,
    Code.reverseExp, Code.reverseLog, Code.twoView,
    Code.addWire, Code.subWire, Code.mulWire, Code.divWire, Gate.nonlinearCost, Nat.add_assoc]

def Code.emitSchedule (c : Code X (ReversePorts X I R)) (primal : I → R)
    (steps : List (ReverseStep X I)) : Code X (ReversePorts X I R) :=
  steps.foldl (fun w step => w.emitStep primal step) c

theorem Code.nonlinearCount_emitSchedule (c : Code X (ReversePorts X I R)) (primal : I → R)
    (steps : List (ReverseStep X I)) :
    (c.emitSchedule primal steps).nonlinearCount =
      c.nonlinearCount + (steps.map ReverseStep.nonlinearCost).sum := by
  induction steps generalizing c with
  | nil => simp [Code.emitSchedule]
  | cons step rest ih =>
    change ((c.emitStep primal step).emitSchedule primal rest).nonlinearCount = _
    simp only [ih, Code.nonlinearCount_emitStep, List.map_cons, List.sum_cons, Nat.add_assoc]

/-- Set up register adjoints from residuals and input adjoints at zero. -/
def Source.initReverse {n : ℕ} (P : Source X n)
    (tests : List (Fin n × Fin n)) : Code X (ReversePorts X (Fin n) (Fin n)) :=
  let base := Code.ofProgram P.toProgram
  let seeded := base.seedAdjoints id tests
  (seeded.zeroAdjoints X).view (fun
    | .inl i => .inr (.inl i)
    | .inr (.inl x) => .inl x
    | .inr (.inr i) => .inr (.inr i))

/-- Emit the original scalar program, its residual seed operations, then
the reverse sweep. The final view returns input adjoints as output ports. -/
def Source.compileReverse {n : ℕ} (P : Source X n)
    (tests : List (Fin n × Fin n)) : Code X X :=
  ((P.initReverse tests).emitSchedule id P.reverseSchedule).view (fun x => .inr (.inl x))

/-- The forward program and seeded reverse program together use at most
three times the original number of nonlinear operations. -/
theorem Source.compileReverse_nonlinearCount {n : ℕ} (P : Source X n)
    (tests : List (Fin n × Fin n)) :
    (P.compileReverse tests).nonlinearCount ≤ 3 * P.toProgram.nonlinearCount := by
  have hg := P.reverseSchedule_cost
  have hs := (Code.ofProgram P.toProgram).seedAdjoints_cost id tests
  simp only [Source.compileReverse, Source.initReverse, Code.nonlinearCount_view, Code.nonlinearCount_emitSchedule,
    Code.nonlinearCount_zeroAdjoints, hs.1, Code.nonlinearCount_ofProgram]
  omega

/-! ## Real-valued execution of the instructions -/

open scoped Classical in
@[simp] theorem Code.value_adjustAtPort (c : Code X R) (dest delta : R) (subtract : Bool)
    (input : X → ℝ) (p : R) :
    (c.adjustAtPort dest delta subtract).value input p =
      ReverseChain.accumulate (c.value input) dest
        (if subtract then -c.value input delta else c.value input delta) p := by
  simp [Code.adjustAtPort]

open scoped Classical in
theorem Code.finishBinary_values (c : Code X (Fin 2 ⊕ R)) (a b : R) (subtractSecond : Bool)
    (input : X → ℝ) (p : R) :
    (c.finishBinary a b subtractSecond).value input p =
      ReverseChain.accumulate
        (ReverseChain.accumulate (fun r => c.value input (.inr r)) a
          (c.value input (.inl 0))) b
          (if subtractSecond then -c.value input (.inl 1) else c.value input (.inl 1)) p := by
  cases subtractSecond <;> simp [Code.finishBinary, ReverseChain.accumulate]

open scoped Classical in
theorem Code.finishUnary_values (c : Code X (Option R)) (a : R) (input : X → ℝ) (p : R) :
    (c.finishUnary a).value input p =
      ReverseChain.accumulate (fun r => c.value input (some r)) a (c.value input none) p := by
  simp [Code.finishUnary, ReverseChain.accumulate]

private theorem accumulate_eq_if {A : Type*} [DecidableEq A]
    (w : A → ℝ) (target : A) (δ : ℝ) :
    ReverseChain.accumulate w target δ =
      fun j => w j + @ite ℝ (j = target) (Classical.propDecidable _) δ 0 := by
  funext j
  by_cases h : j = target <;> simp [ReverseChain.accumulate, h]

/-- A scalar reverse step acting on the values of every named port. -/
def ReverseStep.run (primal : I → R)
    (w : ReversePorts X I R → ℝ) (step : ReverseStep X I) : ReversePorts X I R → ℝ := by
  classical
  let a := fun i => w (.inl i)
  let p := fun i => w (.inr (.inr (primal i)))
  let one := fun i d => ReverseChain.accumulate w (.inl i) d
  let two := fun i j d e => ReverseChain.accumulate (one i d) (.inl j) e
  exact match step with
  | .drop => w
  | .input out x => ReverseChain.accumulate w (.inr (.inl x)) (a out)
  | .add out i j => two i j (a out) (a out)
  | .sub out i j => two i j (a out) (-a out)
  | .mul out i j => two i j (a out * p j) (a out * p i)
  | .div out i j => two i j (a out / p j) (-((a out / p j) * p out))
  | .exp out i => one i (a out * p out)
  | .log out i => one i (a out / p i)

theorem Code.emitStep_values (c : Code X (ReversePorts X I R)) (primal : I → R)
    (step : ReverseStep X I) (input : X → ℝ) :
    (c.emitStep primal step).value input = ReverseStep.run primal (c.value input) step := by
  classical
  funext p
  cases step <;> simp [Code.emitStep, ReverseStep.run, Code.finishBinary_values,
    Code.finishUnary_values, Code.reverseAdd, Code.reverseMul, Code.reverseDiv,
    Code.reverseExp, Code.reverseLog, accumulate_eq_if]

def ReverseStep.runSchedule (primal : I → R) (w : ReversePorts X I R → ℝ)
    (steps : List (ReverseStep X I)) : ReversePorts X I R → ℝ :=
  steps.foldl (ReverseStep.run primal) w

theorem Code.emitSchedule_values (c : Code X (ReversePorts X I R)) (primal : I → R)
    (steps : List (ReverseStep X I)) (input : X → ℝ) :
    (c.emitSchedule primal steps).value input = ReverseStep.runSchedule primal (c.value input) steps := by
  induction steps generalizing c with
  | nil => rfl
  | cons step rest ih =>
    change ((c.emitStep primal step).emitSchedule primal rest).value input =
      ReverseStep.runSchedule primal (ReverseStep.run primal (c.value input) step) rest
    rw [ih, Code.emitStep_values]

def Instruction.tapeStep {n : ℕ} (v : Fin n → ℝ) :
    Instruction X n → ReverseChain.Step ℝ X n
  | .constant _ => .constant
  | .input x => .input x
  | .add a b => .binary a b 1 1
  | .sub a b => .binary a b 1 (-1)
  | .mul a b => .binary a b (v b) (v a)
  | .div a b => .binary a b (v b)⁻¹ (-(v a) / (v b) ^ 2)
  | .exp a => .unary a (Real.exp (v a))
  | .log a => .unary a (v a)⁻¹

/-- The differential tape with the actual values of the forward registers.
The compiler obtains all of these values from the already executed program. -/
def Source.toTape {n : ℕ} (P : Source X n) (input : X → ℝ) : ReverseChain.Tape ℝ X n :=
  match P with
  | .empty => .empty
  | .push prev g => .push (prev.toTape input) (g.tapeStep (prev.toProgram.eval input))

private def mapPorts (f : I → J) : ReversePorts X I R → ReversePorts X J R
  | .inl i => .inl (f i)
  | .inr r => .inr r

private theorem ReverseStep.run_reindex (step : ReverseStep X I) (f : I → J)
    (hf : Function.Injective f) (p : I → R) (p' : J → R) (hp : ∀ i, p' (f i) = p i)
    (w : ReversePorts X J R → ℝ) :
    (fun r => (ReverseStep.run p' w (step.reindex f)) (mapPorts f r)) =
      ReverseStep.run p (fun r => w (mapPorts f r)) step := by
  classical
  funext r
  cases step <;> cases r <;>
    simp [ReverseStep.reindex, ReverseStep.run, accumulate_eq_if, mapPorts, hf.eq_iff, hp]

private theorem ReverseStep.runSchedule_reindex (steps : List (ReverseStep X I)) (f : I → J)
    (hf : Function.Injective f) (p : I → R) (p' : J → R) (hp : ∀ i, p' (f i) = p i)
    (w : ReversePorts X J R → ℝ) :
    (fun r => ReverseStep.runSchedule p' w (steps.map (ReverseStep.reindex f)) (mapPorts f r)) =
      ReverseStep.runSchedule p (fun r => w (mapPorts f r)) steps := by
  induction steps generalizing w with
  | nil => rfl
  | cons step rest ih =>
    change (fun r => ReverseStep.runSchedule p' (ReverseStep.run p' w (step.reindex f))
      (rest.map (ReverseStep.reindex f)) (mapPorts f r)) =
        ReverseStep.runSchedule p (ReverseStep.run p (fun r => w (mapPorts f r)) step) rest
    rw [ih, ReverseStep.run_reindex step f hf p p' hp]

@[simp] theorem ReverseStep.run_keeps_primal (p : I → R) (w : ReversePorts X I R → ℝ)
    (step : ReverseStep X I) (r : R) :
    ReverseStep.run p w step (.inr (.inr r)) = w (.inr (.inr r)) := by
  classical
  cases step <;> simp [ReverseStep.run, ReverseChain.accumulate]

private theorem div_contribution (δ a b : ℝ) :
    -((δ / b) * (a / b)) = δ * (-a / b ^ 2) := by
  simp only [div_eq_mul_inv, ← inv_pow, neg_mul]
  ring

private theorem div_left_contribution (δ b : ℝ) : δ / b = δ * b⁻¹ := div_eq_mul_inv δ b

private theorem Source.eval_succ {n : ℕ} (P : Source X n) (g : Instruction X n)
    (input : X → ℝ) (i : Fin n) :
    (Source.push P g).toProgram.eval input i.succ = P.toProgram.eval input i := by
  simp only [Source.toProgram, Program.eval, Program.runWith, Fin.cons_succ]

private theorem Source.eval_zero {n : ℕ} (P : Source X n) (g : Instruction X n)
    (input : X → ℝ) :
    (Source.push P g).toProgram.eval input 0 =
      g.toGate.runWith id input (· + ·) (· - ·) Unary.value Binary.value
        (P.toProgram.eval input) := by
  simp only [Source.toProgram, Program.eval, Program.runWith, Fin.cons_zero]

/-- The reverse schedule computes the same adjoints as the differential
tape when the immutable ports carry the forward register values. -/
theorem Source.runSchedule_eq_reverse [DecidableEq X] {n : ℕ} (P : Source X n)
    (input : X → ℝ) (primal : Fin n → R) (w : ReversePorts X (Fin n) R → ℝ)
    (hw : ∀ i, w (.inr (.inr (primal i))) = P.toProgram.eval input i) (x : X) :
    ReverseStep.runSchedule primal w P.reverseSchedule (.inr (.inl x)) =
      w (.inr (.inl x)) + (P.toTape input).reverse (fun i => w (.inl i)) x := by
  classical
  induction P with
  | empty => simp [Source.reverseSchedule, ReverseStep.runSchedule, Source.toTape, ReverseChain.Tape.reverse]
  | @push n prev gate ih =>
    let w' := ReverseStep.run primal w (gate.reverseStep 0 Fin.succ)
    let p' : Fin n → R := fun i => primal i.succ
    let old : ReversePorts X (Fin n) R → ℝ := fun r => w' (mapPorts Fin.succ r)
    have hold (i : Fin n) : old (.inr (.inr (p' i))) = prev.toProgram.eval input i := by
      change ReverseStep.run primal w (gate.reverseStep 0 Fin.succ)
        (.inr (.inr (primal i.succ))) = _
      rw [ReverseStep.run_keeps_primal, hw, Source.eval_succ]
    have hshift := congrFun (ReverseStep.runSchedule_reindex prev.reverseSchedule Fin.succ
      (Fin.succ_injective n) p' primal (fun _ => rfl) w') (.inr (.inl x))
    change ReverseStep.runSchedule primal w'
      (prev.reverseSchedule.map (ReverseStep.reindex Fin.succ)) (.inr (.inl x)) =
        ReverseStep.runSchedule p' old prev.reverseSchedule (.inr (.inl x)) at hshift
    change ReverseStep.runSchedule primal w'
      (prev.reverseSchedule.map (ReverseStep.reindex Fin.succ)) (.inr (.inl x)) = _
    rw [hshift, ih p' old hold]
    cases gate <;> simp [old, w', mapPorts, Instruction.reverseStep, ReverseStep.run,
      Source.toTape, ReverseChain.Tape.reverse, Instruction.tapeStep, accumulate_eq_if,
      hw, Source.eval_zero, Source.eval_succ, Gate.runWith, Instruction.toGate, Unary.exp,
      Binary.div, div_contribution, div_left_contribution] <;> ring

/-- The emitted scalar program computes the seeded transpose of the
forward differential. -/
theorem Source.compileReverse_values [DecidableEq X] {n : ℕ} (P : Source X n)
    (tests : List (Fin n × Fin n)) (input : X → ℝ) (x : X) :
    (P.compileReverse tests).value input x =
      (P.toTape input).reverse (ReverseChain.seed (P.toProgram.eval input) tests) x := by
  let c := P.initReverse tests
  have hs := (Code.ofProgram P.toProgram).seedAdjoints_values id tests input
  have hprimal (i : Fin n) : c.value input (.inr (.inr (id i))) = P.toProgram.eval input i := by
    simp [c, Source.initReverse, Code.zeroAdjoints, hs.2]
  have hseed : (fun i => c.value input (.inl i)) =
      ReverseChain.seed (P.toProgram.eval input) tests := by
    funext i
    simp [c, Source.initReverse, Code.zeroAdjoints, hs.1]
  have hzero : c.value input (.inr (.inl x)) = 0 := by
    simp [c, Source.initReverse, Code.zeroAdjoints]
  change ((c.emitSchedule id P.reverseSchedule).value input) (.inr (.inl x)) = _
  rw [Code.emitSchedule_values, P.runSchedule_eq_reverse input id _ hprimal, hseed, hzero, zero_add]

/-- Pair the emitted adjoints with any tangent of the original inputs. -/
theorem Source.dot_compileReverse [Fintype X] [DecidableEq X] {n : ℕ} (P : Source X n)
    (tests : List (Fin n × Fin n)) (input tangent : X → ℝ) :
    ReverseChain.dot ((P.compileReverse tests).value input) tangent =
      ReverseChain.residualDerivative (P.toProgram.eval input) ((P.toTape input).tangents tangent)
        tests := by
  have hvalues : (P.compileReverse tests).value input =
      (P.toTape input).reverse (ReverseChain.seed (P.toProgram.eval input) tests) := by
    funext x
    exact P.compileReverse_values tests input x
  rw [hvalues, ReverseChain.Tape.dot_reverse_seed]

/-! ## Total arithmetic costs -/

def ReverseStep.arithmeticCost : ReverseStep X I → ℕ
  | .drop => 0
  | .input .. => 1
  | .add .. | .sub .. => 2
  | .mul .. | .div .. => 4
  | .exp .. | .log .. => 2

@[simp] theorem ReverseStep.arithmeticCost_reindex (r : ReverseStep X I) (f : I → J) :
    (r.reindex f).arithmeticCost = r.arithmeticCost := by
  cases r <;> rfl

def Instruction.inputLoadCost {n : ℕ} : Instruction X n → ℕ
  | .input _ => 1
  | _ => 0

def Source.inputLoads {n : ℕ} : Source X n → ℕ
  | .empty => 0
  | .push prev gate => prev.inputLoads + gate.inputLoadCost

theorem Instruction.reverseStep_arithmeticCost_le {n : ℕ} (g : Instruction X n)
    (out : I) (old : Fin n → I) :
    (g.reverseStep out old).arithmeticCost ≤ 4 * g.toGate.arithmeticCost + g.inputLoadCost := by
  cases g <;> simp only [Instruction.reverseStep, Instruction.toGate,
    ReverseStep.arithmeticCost, Gate.arithmeticCost, Instruction.inputLoadCost] <;> decide

theorem Source.reverseSchedule_arithmeticCost {n : ℕ} (P : Source X n) :
    (P.reverseSchedule.map ReverseStep.arithmeticCost).sum ≤
      4 * P.toProgram.arithmeticCount + P.inputLoads := by
  induction P with
  | empty => simp [Source.reverseSchedule, Source.toProgram, Program.arithmeticCount, Source.inputLoads]
  | @push n prev gate ih =>
    have hg := gate.reverseStep_arithmeticCost_le (0 : Fin (n + 1)) Fin.succ
    simp only [Source.reverseSchedule, List.map_cons, List.sum_cons, List.map_map,
      Function.comp_def, ReverseStep.arithmeticCost_reindex, Source.toProgram,
      Program.arithmeticCount, Source.inputLoads]
    change (gate.reverseStep 0 Fin.succ).arithmeticCost +
        (prev.reverseSchedule.map ReverseStep.arithmeticCost).sum ≤
      4 * (prev.toProgram.arithmeticCount + gate.toGate.arithmeticCost) +
        (prev.inputLoads + gate.inputLoadCost)
    omega

theorem Code.arithmeticCount_emitStep (c : Code X (ReversePorts X I R)) (primal : I → R)
    (step : ReverseStep X I) :
    (c.emitStep primal step).arithmeticCount = c.arithmeticCount + step.arithmeticCost := by
  cases step <;> simp [Code.emitStep, Code.finishBinary, Code.finishUnary,
    ReverseStep.arithmeticCost, Code.reverseAdd, Code.reverseMul, Code.reverseDiv,
    Code.reverseExp, Code.reverseLog, Code.twoView,
    Code.addWire, Code.subWire, Code.mulWire, Code.divWire, Gate.arithmeticCost, Nat.add_assoc]

theorem Code.arithmeticCount_emitSchedule (c : Code X (ReversePorts X I R)) (primal : I → R)
    (steps : List (ReverseStep X I)) :
    (c.emitSchedule primal steps).arithmeticCount =
      c.arithmeticCount + (steps.map ReverseStep.arithmeticCost).sum := by
  induction steps generalizing c with
  | nil => simp [Code.emitSchedule]
  | cons step rest ih =>
    change ((c.emitStep primal step).emitSchedule primal rest).arithmeticCount = _
    simp only [ih, Code.arithmeticCount_emitStep, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem Code.arithmeticCount_zeroAdjoints (c : Code X R) (I : Type*) :
    (c.zeroAdjoints I).arithmeticCount = c.arithmeticCount := by
  simp [Code.zeroAdjoints, Code.constantWire, Gate.arithmeticCost]

@[simp] theorem Code.arithmeticCount_ofProgram {n : ℕ} (P : Program X n) :
    (Code.ofProgram P).arithmeticCount = P.arithmeticCount := rfl

/-- The arithmetic bound includes one affine accumulation per input
load. A wiring convention with a single representative per input and
direct output wiring of its adjoint could omit these additions. This
emitter charges all input adjoint accumulations, including repeated loads. -/
theorem Source.compileReverse_arithmeticCount {n : ℕ} (P : Source X n)
    (tests : List (Fin n × Fin n)) :
    (P.compileReverse tests).arithmeticCount ≤
      5 * P.toProgram.arithmeticCount + P.inputLoads + 3 * tests.length := by
  have hg := P.reverseSchedule_arithmeticCost
  have hs := (Code.ofProgram P.toProgram).seedAdjoints_cost id tests
  simp only [Source.compileReverse, Source.initReverse, Code.arithmeticCount_view,
    Code.arithmeticCount_emitSchedule, Code.arithmeticCount_zeroAdjoints, hs.2,
    Code.arithmeticCount_ofProgram]
  omega

/-! ## Regularity of the emitted program -/

private theorem div_ne_mul : Binary.div ≠ Binary.mul := by
  intro h
  have h' := congrFun (congrFun (congrArg Binary.value h) (1 : ℝ)) (2 : ℝ)
  norm_num [Binary.div, Binary.mul] at h'

private theorem log_ne_exp : Unary.log ≠ Unary.exp := by
  intro h
  have h' := congrFun (congrArg Unary.value h) (0 : ℝ)
  simp [Unary.log, Unary.exp] at h'

def Code.RegularAt (c : Code X R) (input : X → ℝ) : Prop :=
  c.program.StandardRegularAt input

@[simp] theorem Code.regularAt_ofProgram {n : ℕ} (P : Program X n) (input : X → ℝ) :
    (Code.ofProgram P).RegularAt input ↔ P.StandardRegularAt input := Iff.rfl

@[simp] theorem Code.regularAt_view (c : Code X R) (f : S → R) (input : X → ℝ) :
    (c.view f).RegularAt input ↔ c.RegularAt input := Iff.rfl

@[simp] theorem Code.regularAt_constantWire (c : Code X R) (a : ℝ) (input : X → ℝ) :
    (c.constantWire a).RegularAt input ↔ c.RegularAt input := by
  simp [Code.RegularAt, Code.constantWire, Code.append, Program.StandardRegularAt]

@[simp] theorem Code.regularAt_addWire (c : Code X R) (a b : R) (input : X → ℝ) :
    (c.addWire a b).RegularAt input ↔ c.RegularAt input := by
  simp [Code.RegularAt, Code.addWire, Code.append, Program.StandardRegularAt]

@[simp] theorem Code.regularAt_subWire (c : Code X R) (a b : R) (input : X → ℝ) :
    (c.subWire a b).RegularAt input ↔ c.RegularAt input := by
  simp [Code.RegularAt, Code.subWire, Code.append, Program.StandardRegularAt]

@[simp] theorem Code.regularAt_mulWire (c : Code X R) (a b : R) (input : X → ℝ) :
    (c.mulWire a b).RegularAt input ↔ c.RegularAt input := by
  simp [Code.RegularAt, Code.mulWire, Code.append, Program.StandardRegularAt]

@[simp] theorem Code.regularAt_divWire (c : Code X R) (a b : R) (input : X → ℝ) :
    (c.divWire a b).RegularAt input ↔ c.RegularAt input ∧ c.value input b ≠ 0 := by
  simp [Code.RegularAt, Code.divWire, Code.append, Code.value, Program.StandardRegularAt,
    div_ne_mul]

@[simp] theorem Code.regularAt_adjustAtPort (c : Code X R) (a b : R) (subtract : Bool)
    (input : X → ℝ) :
    (c.adjustAtPort a b subtract).RegularAt input ↔ c.RegularAt input := by
  cases subtract <;> simp [Code.adjustAtPort, Code.adjust]

@[simp] theorem Code.regularAt_zeroAdjoints (c : Code X R) (I : Type*) (input : X → ℝ) :
    (c.zeroAdjoints I).RegularAt input ↔ c.RegularAt input := by
  simp [Code.zeroAdjoints]

@[simp] theorem Code.regularAt_seedAdjoints {n : ℕ} (c : Code X R) (primal : Fin n → R)
    (tests : List (Fin n × Fin n)) (input : X → ℝ) :
    (c.seedAdjoints primal tests).RegularAt input ↔ c.RegularAt input := by
  induction tests with
  | nil => simp [Code.seedAdjoints, Code.zeroAdjoints]
  | cons e rest ih => simp [Code.seedAdjoints, Code.adjust, ih]

def ReverseStep.DivisorsOK (v : I → ℝ) : ReverseStep X I → Prop
  | .div _ _ b | .log _ b => v b ≠ 0
  | _ => True

@[simp] theorem ReverseStep.divisorsOK_reindex (v : J → ℝ) (f : I → J)
    (g : ReverseStep X I) : (g.reindex f).DivisorsOK v ↔ g.DivisorsOK (v ∘ f) := by
  cases g <;> rfl

theorem Source.reverseSchedule_divisorsOK {n : ℕ} (P : Source X n) (input : X → ℝ)
    (h : P.toProgram.StandardRegularAt input) :
    ∀ g ∈ P.reverseSchedule, g.DivisorsOK (P.toProgram.eval input) := by
  induction P with
  | empty => simp [Source.reverseSchedule]
  | @push n prev gate ih =>
    intro g hg
    rw [Source.reverseSchedule, List.mem_cons] at hg
    have hprev : prev.toProgram.StandardRegularAt input := h.1
    rcases hg with rfl | hg
    · cases gate with
      | div a b =>
        simpa [Instruction.reverseStep, ReverseStep.DivisorsOK, Source.eval_succ] using
          (show prev.toProgram.eval input b ≠ 0 by
            have hd : Binary.div = Binary.mul ∨
                (Binary.div = Binary.div ∧ prev.toProgram.eval input b ≠ 0) := h.2
            simpa [div_ne_mul] using hd)
      | log a =>
        simpa [Instruction.reverseStep, ReverseStep.DivisorsOK, Source.eval_succ] using
          (show prev.toProgram.eval input a ≠ 0 by
            have hl : 0 < prev.toProgram.eval input a := by
              have hl : Unary.log = Unary.exp ∨
                  (Unary.log = Unary.log ∧ 0 < prev.toProgram.eval input a) := h.2
              simpa [log_ne_exp] using hl
            exact hl.ne')
      | constant _ => trivial
      | input _ => trivial
      | add _ _ => trivial
      | sub _ _ => trivial
      | mul _ _ => trivial
      | exp _ => trivial
    · obtain ⟨step, hm, rfl⟩ := List.mem_map.mp hg
      simpa [ReverseStep.divisorsOK_reindex, Function.comp_def, Source.eval_succ] using ih hprev step hm

theorem Code.regularAt_emitStep (c : Code X (ReversePorts X I R))
    (primal : I → R) (input : X → ℝ) (step : ReverseStep X I) :
    (c.emitStep primal step).RegularAt input ↔ c.RegularAt input ∧
      step.DivisorsOK (fun i => c.value input (.inr (.inr (primal i)))) := by
  cases step <;> simp [Code.emitStep, Code.finishUnary, Code.finishBinary, ReverseStep.DivisorsOK,
    Code.reverseAdd, Code.reverseMul, Code.reverseDiv, Code.reverseExp, Code.reverseLog, Code.twoView]

theorem Code.regularAt_emitSchedule (c : Code X (ReversePorts X I R))
    (primal : I → R) (input : X → ℝ) (steps : List (ReverseStep X I))
    (hc : c.RegularAt input)
    (hsteps : ∀ g ∈ steps, g.DivisorsOK (fun i => c.value input (.inr (.inr (primal i))))) :
    (c.emitSchedule primal steps).RegularAt input := by
  induction steps generalizing c with
  | nil => exact hc
  | cons step rest ih =>
    change ((c.emitStep primal step).emitSchedule primal rest).RegularAt input
    refine ih _ ((Code.regularAt_emitStep c primal input step).mpr ⟨hc, hsteps step (by simp)⟩) ?_
    intro g hg
    rw [Code.emitStep_values]
    simp only [ReverseStep.run_keeps_primal]
    exact hsteps g (List.mem_cons_of_mem _ hg)

/-- Every reverse division uses a denominator already certified nonzero by
regularity of a forward division or logarithm. -/
theorem Source.compileReverse_regularAt {n : ℕ} (P : Source X n)
    (tests : List (Fin n × Fin n)) (input : X → ℝ)
    (h : P.toProgram.StandardRegularAt input) :
    (P.compileReverse tests).program.StandardRegularAt input := by
  let c := P.initReverse tests
  have hs := (Code.ofProgram P.toProgram).seedAdjoints_values id tests input
  have hprimal : (fun i => c.value input (.inr (.inr (id i)))) = P.toProgram.eval input := by
    funext i
    simp [c, Source.initReverse, Code.zeroAdjoints, hs.2]
  have hc : c.RegularAt input := by
    simpa [c, Source.initReverse] using h
  change (c.emitSchedule id P.reverseSchedule).RegularAt input
  apply Code.regularAt_emitSchedule _ _ _ _ hc
  rw [hprimal]
  exact P.reverseSchedule_divisorsOK input h

/-- A program certified regular for the standard gates can use the emitted
compiler by taking its standard-gate source representation. -/
theorem exists_source_of_standardRegularAt {n : ℕ} (P : Program X n)
    (input : X → ℝ) (h : P.StandardRegularAt input) :
    ∃ Q : Source X n, Q.toProgram = P := by
  induction P with
  | empty => exact ⟨Source.empty, rfl⟩
  | @push n prev gate ih =>
    obtain ⟨Q, hQ⟩ := ih h.1
    have lift (g : Instruction X n) (hg : g.toGate = gate) :
        (Q.push g).toProgram = prev.push gate := by
      simp only [Source.toProgram, hQ, hg]
    cases gate with
    | constant a => exact ⟨Q.push (.constant a), lift _ rfl⟩
    | input x => exact ⟨Q.push (.input x), lift _ rfl⟩
    | add a b => exact ⟨Q.push (.add a b), lift _ rfl⟩
    | sub a b => exact ⟨Q.push (.sub a b), lift _ rfl⟩
    | unary op a =>
      have hs : op = Unary.exp ∨ (op = Unary.log ∧ 0 < prev.eval input a) := h.2
      rcases hs with rfl | ⟨rfl, _⟩
      · exact ⟨Q.push (.exp a), lift _ rfl⟩
      · exact ⟨Q.push (.log a), lift _ rfl⟩
    | binary op a b =>
      have hs : op = Binary.mul ∨ (op = Binary.div ∧ prev.eval input b ≠ 0) := h.2
      rcases hs with rfl | ⟨rfl, _⟩
      · exact ⟨Q.push (.mul a b), lift _ rfl⟩
      · exact ⟨Q.push (.div a b), lift _ rfl⟩

end MatrixComplexity.MatrixProductVerification.ReverseCompiler
