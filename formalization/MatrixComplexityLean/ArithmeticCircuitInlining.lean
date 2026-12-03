import MatrixComplexityLean.ArithmeticCircuitDepth

/-!
# Inlining an arithmetic program on existing wires

An input read in the inner program reuses its named wire. Constants and
arithmetic instructions are appended to the outer program. Both the old
ports and the inner program's registers remain accessible.
-/

noncomputable section

namespace MatrixComplexity.MatrixProductVerification.AnalyticRank

variable {U V : Type*}

def Gate.renameInputs {n : ℕ} (f : U → V) : Gate U n → Gate V n
  | .input u => .input (f u)
  | .constant a => .constant a
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .unary op a => .unary op a
  | .binary op a b => .binary op a b

def Program.renameInputs (f : U → V) {n : ℕ} : Program U n → Program V n
  | .empty => .empty
  | .push prev g => .push (prev.renameInputs f) (g.renameInputs f)

def Gate.ReadsOnly {n : ℕ} (ok : U → Prop) : Gate U n → Prop
  | .input u => ok u
  | _ => True

def Program.ReadsOnly (ok : U → Prop) {n : ℕ} : Program U n → Prop
  | .empty => True
  | .push prev g => prev.ReadsOnly ok ∧ g.ReadsOnly ok

theorem Program.renameInputs_readsOnly {n : ℕ} (P : Program U n) (f : U → V)
    (ok : V → Prop) (h : ∀ u, ok (f u)) : (P.renameInputs f).ReadsOnly ok := by
  induction P with
  | empty => trivial
  | push prev g ih =>
    refine ⟨ih, ?_⟩
    cases g
    case input u => exact h u
    all_goals trivial

@[simp] theorem Program.eval_renameInputs {n : ℕ} (P : Program U n) (f : U → V)
    (input : V → ℝ) : (P.renameInputs f).eval input = P.eval (input ∘ f) := by
  induction P with
  | empty => rfl
  | push prev g ih =>
    simp only [Program.renameInputs, Program.eval, Program.runWith] at ih ⊢
    rw [ih]
    cases g <;> rfl

@[simp] theorem Program.wireDepth_renameInputs {n : ℕ} (P : Program U n) (f : U → V) :
    (P.renameInputs f).wireDepth = P.wireDepth := by
  induction P with
  | empty => rfl
  | push prev g ih =>
    simp only [Program.renameInputs, Program.wireDepth, Program.runWith] at ih ⊢
    rw [ih]
    cases g <;> rfl

@[simp] theorem Program.depth_renameInputs {n : ℕ} (P : Program U n) (f : U → V) :
    (P.renameInputs f).depth = P.depth := by
  simp [Program.depth]

@[simp] theorem Program.arithmeticCount_renameInputs {n : ℕ} (P : Program U n) (f : U → V) :
    (P.renameInputs f).arithmeticCount = P.arithmeticCount := by
  induction P with
  | empty => rfl
  | push prev g ih =>
    cases g <;> simp [Program.renameInputs, Program.arithmeticCount, Gate.renameInputs,
      Gate.arithmeticCost, ih]

end MatrixComplexity.MatrixProductVerification.AnalyticRank

namespace MatrixComplexity.MatrixProductVerification.ReverseCompiler

open AnalyticRank

variable {X R T : Type*}

private def registerView {n : ℕ} (current : T) (earlier : Fin n → T) (outer : R → T) :
    Fin (n + 1) ⊕ R → T
  | .inl i => Fin.cases current earlier i
  | .inr r => outer r

private def Code.aliasRegister {n : ℕ} (c : Code X (Fin n ⊕ R)) (r : R) :
    Code X (Fin (n + 1) ⊕ R) :=
  c.view (registerView (.inr r) Sum.inl Sum.inr)

private def Code.appendRegister {n : ℕ} (c : Code X (Fin n ⊕ R)) (g : Gate X c.length) :
    Code X (Fin (n + 1) ⊕ R) :=
  (c.append g).view (registerView none (fun i => some (.inl i)) (fun r => some (.inr r)))

private def Code.inlineStep {n : ℕ} (c : Code X (Fin n ⊕ R)) :
    Gate R n → Code X (Fin (n + 1) ⊕ R)
  | .input r => c.aliasRegister r
  | .constant a => c.appendRegister (.constant a)
  | .add a b => c.appendRegister (.add (c.port (.inl a)) (c.port (.inl b)))
  | .sub a b => c.appendRegister (.sub (c.port (.inl a)) (c.port (.inl b)))
  | .unary op a => c.appendRegister (.unary op (c.port (.inl a)))
  | .binary op a b => c.appendRegister (.binary op (c.port (.inl a)) (c.port (.inl b)))

/-- Inline a program using the outer named ports as its input wires. -/
def Code.inlineProgram (outer : Code X R) : {n : ℕ} → Program R n → Code X (Fin n ⊕ R)
  | _, .empty => outer.view (fun
      | .inl i => Fin.elim0 i
      | .inr r => r)
  | _, .push prev gate => (outer.inlineProgram prev).inlineStep gate

private theorem Code.inlineStep_value_outer {n : ℕ} (c : Code X (Fin n ⊕ R))
    (g : Gate R n) (input : X → ℝ) (r : R) :
    (c.inlineStep g).value input (.inr r) = c.value input (.inr r) := by
  cases g <;> simp [Code.inlineStep, Code.aliasRegister, Code.appendRegister, registerView]

private theorem Code.inlineStep_value_succ {n : ℕ} (c : Code X (Fin n ⊕ R))
    (g : Gate R n) (input : X → ℝ) (i : Fin n) :
    (c.inlineStep g).value input (.inl i.succ) = c.value input (.inl i) := by
  cases g <;> simp [Code.inlineStep, Code.aliasRegister, Code.appendRegister, registerView]

private theorem Code.inlineStep_value_zero {n : ℕ} (c : Code X (Fin n ⊕ R))
    (g : Gate R n) (input : X → ℝ) :
    (c.inlineStep g).value input (.inl 0) =
      g.runWith id (fun r => c.value input (.inr r)) (· + ·) (· - ·) Unary.value Binary.value
        (fun i => c.value input (.inl i)) := by
  cases g <;> simp [Code.inlineStep, Code.aliasRegister, Code.appendRegister,
    registerView, Gate.runWith, Code.value_append_new]
  all_goals rfl

@[simp] theorem Code.inlineProgram_value_outer (outer : Code X R) {n : ℕ}
    (inner : Program R n) (input : X → ℝ) (r : R) :
    (outer.inlineProgram inner).value input (.inr r) = outer.value input r := by
  induction inner with
  | empty => rfl
  | push prev gate ih => rw [Code.inlineProgram, Code.inlineStep_value_outer, ih]

private theorem eval_push_zero {n : ℕ} (P : Program R n) (g : Gate R n) (input : R → ℝ) :
    (P.push g).eval input 0 =
      g.runWith id input (· + ·) (· - ·) Unary.value Binary.value (P.eval input) := by
  simp only [Program.eval, Program.runWith, Fin.cons_zero]

private theorem eval_push_succ {n : ℕ} (P : Program R n) (g : Gate R n) (input : R → ℝ)
    (i : Fin n) : (P.push g).eval input i.succ = P.eval input i := by
  simp only [Program.eval, Program.runWith, Fin.cons_succ]

@[simp] theorem Code.inlineProgram_value_register (outer : Code X R) {n : ℕ}
    (inner : Program R n) (input : X → ℝ) (i : Fin n) :
    (outer.inlineProgram inner).value input (.inl i) = inner.eval (outer.value input) i := by
  induction inner with
  | empty => exact Fin.elim0 i
  | push prev gate ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Code.inlineProgram, Code.inlineStep_value_zero, eval_push_zero]
      simp only [Code.inlineProgram_value_outer, ih]
    · rw [Code.inlineProgram, Code.inlineStep_value_succ, eval_push_succ, ih]

private theorem Code.inlineStep_arithmeticCount {n : ℕ} (c : Code X (Fin n ⊕ R))
    (g : Gate R n) : (c.inlineStep g).arithmeticCount = c.arithmeticCount + g.arithmeticCost := by
  cases g <;> simp [Code.inlineStep, Code.appendRegister, Code.aliasRegister, Gate.arithmeticCost]

private theorem Code.inlineStep_nonlinearCount {n : ℕ} (c : Code X (Fin n ⊕ R))
    (g : Gate R n) : (c.inlineStep g).nonlinearCount = c.nonlinearCount + g.nonlinearCost := by
  cases g <;> simp [Code.inlineStep, Code.appendRegister, Code.aliasRegister, Gate.nonlinearCost]

theorem Code.inlineProgram_arithmeticCount (outer : Code X R) {n : ℕ} (inner : Program R n) :
    (outer.inlineProgram inner).arithmeticCount = outer.arithmeticCount + inner.arithmeticCount := by
  induction inner with
  | empty => simp [Code.inlineProgram, Program.arithmeticCount]
  | push prev gate ih =>
    rw [Code.inlineProgram, Code.inlineStep_arithmeticCount, ih, Program.arithmeticCount, Nat.add_assoc]

theorem Code.inlineProgram_nonlinearCount (outer : Code X R) {n : ℕ} (inner : Program R n) :
    (outer.inlineProgram inner).nonlinearCount = outer.nonlinearCount + inner.nonlinearCount := by
  induction inner with
  | empty => simp [Code.inlineProgram, Program.nonlinearCount]
  | push prev gate ih =>
    rw [Code.inlineProgram, Code.inlineStep_nonlinearCount, ih, Program.nonlinearCount, Nat.add_assoc]

private def gateRegularAt {n : ℕ} (values : Fin n → ℝ) : Gate R n → Prop
  | .unary op a => op = Unary.exp ∨ (op = Unary.log ∧ 0 < values a)
  | .binary op _ b => op = Binary.mul ∨ (op = Binary.div ∧ values b ≠ 0)
  | _ => True

private theorem regularAt_push {n : ℕ} (P : Program R n) (g : Gate R n) (input : R → ℝ) :
    (P.push g).StandardRegularAt input ↔ P.StandardRegularAt input ∧ gateRegularAt (P.eval input) g := by
  cases g <;> rfl

private theorem Code.inlineStep_regularAt {n : ℕ} (c : Code X (Fin n ⊕ R)) (g : Gate R n)
    (input : X → ℝ) : (c.inlineStep g).RegularAt input ↔
      c.RegularAt input ∧ gateRegularAt (fun i => c.value input (.inl i)) g := by
  cases g
  case input r => simp [Code.inlineStep, Code.aliasRegister, gateRegularAt]
  all_goals rfl

/-- Inlining preserves precisely the outer and inner gate domains. -/
theorem Code.inlineProgram_regularAt (outer : Code X R) {n : ℕ} (inner : Program R n)
    (input : X → ℝ) : (outer.inlineProgram inner).RegularAt input ↔
      outer.RegularAt input ∧ inner.StandardRegularAt (outer.value input) := by
  induction inner with
  | empty => simp [Code.inlineProgram, Program.StandardRegularAt]
  | push prev gate ih =>
    rw [Code.inlineProgram, Code.inlineStep_regularAt, ih, regularAt_push]
    simp only [Code.inlineProgram_value_register, and_assoc]

private def gateDepthOn {n : ℕ} (inputs : R → ℕ) (parents : Fin n → ℕ) : Gate R n → ℕ
  | .input r => inputs r
  | g => g.wireDepth parents

private theorem gateDepthOn_le {n : ℕ} (g : Gate R n) (inputs : R → ℕ)
    (parents existing : Fin n → ℕ) (d : ℕ) (hi : g.ReadsOnly fun r => inputs r ≤ d)
    (hp : ∀ i, parents i ≤ d + existing i) :
    gateDepthOn inputs parents g ≤ d + g.wireDepth existing := by
  have hbin (a b : Fin n) : max (parents a) (parents b) + 1 ≤ d + (max (existing a) (existing b) + 1) := by
    have ha := (hp a).trans (Nat.add_le_add_left (le_max_left (existing a) (existing b)) d)
    have hb := (hp b).trans (Nat.add_le_add_left (le_max_right (existing a) (existing b)) d)
    simpa only [Nat.add_assoc] using Nat.add_le_add_right (max_le ha hb) 1
  cases g with
  | input r => simpa [gateDepthOn, Gate.wireDepth, Gate.runWith, Gate.ReadsOnly] using hi
  | constant a => simp [gateDepthOn, Gate.wireDepth, Gate.runWith]
  | add a b => exact hbin a b
  | sub a b => exact hbin a b
  | unary op a => simpa only [gateDepthOn, Gate.wireDepth, Gate.runWith, Nat.add_assoc] using
      Nat.add_le_add_right (hp a) 1
  | binary op a b => exact hbin a b

private theorem Code.inlineStep_depth_outer {n : ℕ} (c : Code X (Fin n ⊕ R))
    (g : Gate R n) (r : R) :
    (c.inlineStep g).portDepth (.inr r) = c.portDepth (.inr r) := by
  cases g <;> simp [Code.inlineStep, Code.aliasRegister, Code.appendRegister, registerView]

private theorem Code.inlineStep_depth_succ {n : ℕ} (c : Code X (Fin n ⊕ R))
    (g : Gate R n) (i : Fin n) :
    (c.inlineStep g).portDepth (.inl i.succ) = c.portDepth (.inl i) := by
  cases g <;> simp [Code.inlineStep, Code.aliasRegister, Code.appendRegister, registerView]

private theorem Code.inlineStep_depth_zero {n : ℕ} (c : Code X (Fin n ⊕ R)) (g : Gate R n) :
    (c.inlineStep g).portDepth (.inl 0) =
      gateDepthOn (fun r => c.portDepth (.inr r)) (fun i => c.portDepth (.inl i)) g := by
  cases g <;> simp [Code.inlineStep, Code.aliasRegister, Code.appendRegister, registerView,
    gateDepthOn, Gate.wireDepth, Gate.runWith]
  all_goals rfl

private theorem Code.inlineStep_program_depth {n : ℕ} (c : Code X (Fin n ⊕ R)) (g : Gate R n) :
    (c.inlineStep g).program.depth = max c.program.depth ((c.inlineStep g).portDepth (.inl 0)) := by
  cases g
  case input r =>
    simp [Code.inlineStep, Code.aliasRegister, registerView, max_eq_left (c.portDepth_le_depth (.inr r))]
  all_goals simp [Code.inlineStep, Code.appendRegister, registerView]

@[simp] theorem Code.inlineProgram_depth_outer (outer : Code X R) {n : ℕ}
    (inner : Program R n) (r : R) :
    (outer.inlineProgram inner).portDepth (.inr r) = outer.portDepth r := by
  induction inner with
  | empty => rfl
  | push prev gate ih => rw [Code.inlineProgram, Code.inlineStep_depth_outer, ih]

theorem Code.inlineProgram_depth_register_of_reads (outer : Code X R) {n : ℕ}
    (inner : Program R n) (i : Fin n) (d : ℕ) (h : inner.ReadsOnly fun r => outer.portDepth r ≤ d) :
    (outer.inlineProgram inner).portDepth (.inl i) ≤ d + inner.wireDepth i := by
  induction inner with
  | empty => exact Fin.elim0 i
  | push prev gate ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Code.inlineProgram, Code.inlineStep_depth_zero, Program.wireDepth_push_zero]
      refine gateDepthOn_le gate _ _ _ _ ?_ (fun j => ih j h.1)
      cases gate <;> simpa only [Gate.ReadsOnly, Code.inlineProgram_depth_outer] using h.2
    · rw [Code.inlineProgram, Code.inlineStep_depth_succ, Program.wireDepth_push_succ]
      exact ih j h.1

theorem Code.inlineProgram_depth_register (outer : Code X R) {n : ℕ}
    (inner : Program R n) (i : Fin n) :
    (outer.inlineProgram inner).portDepth (.inl i) ≤ outer.program.depth + inner.wireDepth i := by
  apply outer.inlineProgram_depth_register_of_reads inner i
  clear i
  induction inner with
  | empty => trivial
  | push prev gate ih =>
    refine ⟨ih, ?_⟩
    cases gate
    case input r => exact outer.portDepth_le_depth r
    all_goals trivial

theorem Code.inlineProgram_depth_le_of_reads (outer : Code X R) {n : ℕ} (inner : Program R n)
    (d : ℕ) (h : inner.ReadsOnly fun r => outer.portDepth r ≤ d) :
    (outer.inlineProgram inner).program.depth ≤ max outer.program.depth (d + inner.depth) := by
  induction inner with
  | empty =>
    simp only [Code.inlineProgram, Code.depth_view]
    exact le_max_left _ _
  | push prev gate ih =>
    have hnew := outer.inlineProgram_depth_register_of_reads (prev.push gate) 0 d h
    have hold : prev.depth ≤ (prev.push gate).depth := by
      rw [Program.depth_push]
      exact le_max_left _ _
    have hnew' := hnew.trans (Nat.add_le_add_left ((prev.push gate).wireDepth_le_depth 0) d)
    rw [Code.inlineProgram] at hnew' ⊢
    rw [Code.inlineStep_program_depth]
    exact max_le ((ih h.1).trans (max_le_max le_rfl (Nat.add_le_add_left hold d)))
      (hnew'.trans (le_max_right _ _))

theorem Code.inlineProgram_depth_le (outer : Code X R) {n : ℕ} (inner : Program R n) :
    (outer.inlineProgram inner).program.depth ≤ outer.program.depth + inner.depth := by
  induction inner with
  | empty =>
    rw [Code.inlineProgram, Code.depth_view]
    omega
  | push prev gate ih =>
    have hnew := outer.inlineProgram_depth_register (prev.push gate) 0
    have hold : prev.depth ≤ (prev.push gate).depth := by
      rw [Program.depth_push]
      exact le_max_left _ _
    have hnew' := hnew.trans (Nat.add_le_add_left ((prev.push gate).wireDepth_le_depth 0) _)
    rw [Code.inlineProgram] at hnew' ⊢
    rw [Code.inlineStep_program_depth]
    exact max_le (ih.trans (Nat.add_le_add_left hold _)) hnew'

end MatrixComplexity.MatrixProductVerification.ReverseCompiler
