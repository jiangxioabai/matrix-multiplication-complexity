import MatrixComplexityLean.PolynomialAttentionJetCircuit
import MatrixComplexityLean.ArithmeticFormula
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Emitting the scalar Taylor-simulation circuit

Each bounded Taylor step is a finite family of arithmetic formulas in
the previously emitted coefficient ports. The formulas are inlined
once for the current gate. Reads of all earlier coefficient arrays are
aliases, so sharing is preserved across source gates.
-/

namespace MatrixComplexity.ExactPolynomialAttention.JetCircuit

open ArithmeticInputCode
open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
open scoped BigOperators

noncomputable section

universe u v w
variable {X : Type u} {I : Type v}

open ArithmeticFormula

private abbrev JetFormulas (D : ℕ) (I : Type v) := Fin (D + 1) → Formula I

private def formulaConstant {D : ℕ} (a : ℝ) : JetFormulas D I :=
  fun k => .scalar (if k.val = 0 then a else 0)

private def formulaWithZeroPadding {D : ℕ} (a : JetFormulas D I) (k : ℕ) : Formula I :=
  if h : k < D + 1 then a ⟨k, h⟩ else .scalar 0

private def formulaMultiply {D : ℕ} (a b : JetFormulas D I) : JetFormulas D I :=
  fun k => Formula.sumRange (fun j => .binary .mul
    (formulaWithZeroPadding a j) (formulaWithZeroPadding b (k.val - j))) (k.val + 1)

private def formulaPower {D : ℕ} (a : JetFormulas D I) : ℕ → JetFormulas D I
  | 0 => formulaConstant 1
  | j + 1 => formulaMultiply (formulaPower a j) a

private def formulaExpand {D : ℕ} (op : Expansion) (c : ℝ) (a : JetFormulas D I) : JetFormulas D I :=
  fun k => Formula.sumRange (fun j => .binary .mul (.scalar (scalar op c j))
    (formulaPower (fun m => .binary .sub (a m) (formulaConstant c m)) j k)) (D + 1)

@[simp] private theorem formulaConstant_value {D : ℕ} (c : ℝ) (v : I → ℝ) (k : Fin (D + 1)) :
    (formulaConstant c k).value v = constant c k := rfl

@[simp] private theorem formulaWithZeroPadding_value {D : ℕ} (a : JetFormulas D I) (v : I → ℝ) (k : ℕ) :
    (formulaWithZeroPadding a k).value v = withZeroPadding (fun j => (a j).value v) k := by
  simp only [formulaWithZeroPadding, withZeroPadding]
  split <;> rfl

@[simp] private theorem formulaMultiply_value {D : ℕ} (a b : JetFormulas D I) (v : I → ℝ) (k : Fin (D + 1)) :
    (formulaMultiply a b k).value v = multiply (fun j => (a j).value v) (fun j => (b j).value v) k := by
  simp only [formulaMultiply, multiply, Formula.sumRange_value, Formula.value, Operation.value,
    formulaWithZeroPadding_value, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

@[simp] private theorem formulaPower_value {D : ℕ} (a : JetFormulas D I) (v : I → ℝ)
    (j : ℕ) (k : Fin (D + 1)) :
    (formulaPower a j k).value v = power (fun m => (a m).value v) j k := by
  induction j generalizing k with
  | zero => simp only [formulaPower, power, formulaConstant_value]
  | succ j ih => simp only [formulaPower, power, formulaMultiply_value, ih]

@[simp] private theorem formulaExpand_value {D : ℕ} (op : Expansion) (c : ℝ) (a : JetFormulas D I)
    (v : I → ℝ) (k : Fin (D + 1)) :
    (formulaExpand op c a k).value v = expand op c (fun i => (a i).value v) k := by
  simp only [formulaExpand, expand, Formula.sumRange_value, Formula.value, Operation.value, formulaPower_value,
    formulaConstant_value, Algebra.algebraMap_self]
  rfl

private abbrev CoefficientPorts (X : Type u) (n D : ℕ) := X ⊕ (Fin n × Fin (D + 1))

private def instructionFormulas {D n : ℕ} (b : X → ℝ) (c : Fin n → ℝ) :
    Instruction X n → JetFormulas D (CoefficientPorts X n D)
  | .constant a => formulaConstant a
  | .input x => fun k => if k.val = 0 then .scalar (b x) else if k.val = 1 then .read (.inl x) else .scalar 0
  | .add a a' => fun k => .binary .add (.read (.inr (a, k))) (.read (.inr (a', k)))
  | .sub a a' => fun k => .binary .sub (.read (.inr (a, k))) (.read (.inr (a', k)))
  | .mul a a' => formulaMultiply (fun k => .read (.inr (a, k))) (fun k => .read (.inr (a', k)))
  | .div a a' => formulaMultiply (fun k => .read (.inr (a, k)))
    (formulaExpand .reciprocal (c a') (fun k => .read (.inr (a', k))))
  | .exp a => formulaExpand .exp (c a) (fun k => .read (.inr (a, k)))
  | .log a => formulaExpand .log (c a) (fun k => .read (.inr (a, k)))

private theorem instructionFormulas_value {D n : ℕ} (b x : X → ℝ) (c : Fin n → ℝ)
    (v : Fin n → Coefficients D ℝ) (g : Instruction X n) (k : Fin (D + 1)) :
    (instructionFormulas b c g k).value (Sum.elim x (fun p => v p.1 p.2)) = step b x c v g k := by
  cases g with
  | input i =>
    by_cases h₀ : k.val = 0
    · have h₁ : k.val ≠ 1 := by omega
      simp [instructionFormulas, Formula.value, step, affineCoefficients, h₀, h₁, Algebra.algebraMap_self]
    · by_cases h₁ : k.val = 1 <;>
        simp [instructionFormulas, Formula.value, step, affineCoefficients, h₀, h₁]
  | _ => simp [instructionFormulas, Formula.value, Operation.value, step, Algebra.algebraMap_self]

private def advancePorts {D n : ℕ} :
    CoefficientPorts X (n + 1) D → Fin (D + 1) ⊕ CoefficientPorts X n D
  | .inl x => .inr (.inl x)
  | .inr (i, k) => Fin.cases (.inl k) (fun j => .inr (.inr (j, k))) i

/-- Compile jets over the direction variables already named by `outer`.
The circuit emits only addition, subtraction, and multiplication. -/
def compileOn {R : Type w} (D : ℕ) (outer : Code X R) (directions : X → R) (b : X → ℝ) :
    {n : ℕ} → Source X n → Code X (CoefficientPorts X n D)
  | _, .empty => outer.view (Sum.elim directions (fun p => Fin.elim0 p.1))
  | _, .push prev g =>
    let old := compileOn D outer directions b prev
    let next := emitFamily old id (D + 1) (instructionFormulas b (prev.toProgram.eval b) g)
    next.view advancePorts

def emittedOperations (D : ℕ) (b : X → ℝ) : {n : ℕ} → Source X n → ℕ
  | _, .empty => 0
  | _, .push prev g => emittedOperations D b prev +
    ∑ k : Fin (D + 1), (instructionFormulas b (prev.toProgram.eval b) g k).operations

theorem compileOn_spec {R : Type w} {n : ℕ} (D : ℕ) (outer : Code X R) (directions : X → R)
    (b : X → ℝ) (P : Source X n) :
    let d := compileOn D outer directions b P
    (∀ input x, d.value input (.inl x) = outer.value input (directions x)) ∧
    (∀ input i k, d.value input (.inr (i,k)) =
      evaluate D b (fun x => outer.value input (directions x)) P i k) ∧
    d.arithmeticCount = outer.arithmeticCount + emittedOperations D b P ∧
    (d.DivisionFree ↔ outer.DivisionFree) := by
  induction P with
  | empty =>
    exact ⟨fun _ _ => rfl, fun _ i => Fin.elim0 i, by simp [compileOn, emittedOperations], Iff.rfl⟩
  | push prev g ih =>
    let old := compileOn D outer directions b prev
    let fs := instructionFormulas (D := D) b (prev.toProgram.eval b) g
    obtain ⟨hout, hcoeff, hwork, hfree⟩ := ih
    obtain ⟨hold, hnew, hcost, hdf⟩ := emitFamily_spec old id (D + 1) fs
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro input x
      change (emitFamily old id (D + 1) fs).value input (.inr (.inl x)) = _
      exact (hold input (.inl x)).trans (hout input x)
    · intro input i k
      refine Fin.cases ?_ (fun j => ?_) i
      · change (emitFamily old id (D + 1) fs).value input (.inl k) = _
        have hport : (fun p => old.value input (id p)) = Sum.elim
            (fun x => outer.value input (directions x))
            (fun p => evaluate D b (fun x => outer.value input (directions x)) prev p.1 p.2) := by
          funext p
          cases p with
          | inl x => exact hout input x
          | inr p => exact hcoeff input p.1 p.2
        rw [hnew, hport]
        exact instructionFormulas_value b _ _ _ g k
      · change (emitFamily old id (D + 1) fs).value input (.inr (.inr (j,k))) = _
        exact (hold input (.inr (j,k))).trans (hcoeff input j k)
    · change (emitFamily old id (D + 1) fs).arithmeticCount = _
      rw [hcost, show old.arithmeticCount = _ from hwork, emittedOperations, Nat.add_assoc]
    · change (emitFamily old id (D + 1) fs).DivisionFree ↔ outer.DivisionFree
      exact hdf.trans hfree

/-- Work for one coefficient of a convolution with bounded operand costs. -/
def convolutionCost (D a b : ℕ) := (D + 1) * (a + b + 2)

private theorem multiply_operations {D l r : ℕ} (a b : JetFormulas D I)
    (ha : ∀ k, (a k).operations ≤ l) (hb : ∀ k, (b k).operations ≤ r)
    (k : Fin (D+1)) : (formulaMultiply a b k).operations ≤ convolutionCost D l r := by
  rw [formulaMultiply, Formula.sumRange_operations]
  have h (i : ℕ) : (formulaWithZeroPadding a i).operations +
      (formulaWithZeroPadding b (k.val-i)).operations + 1 ≤ l+r+1 := by
    apply Nat.add_le_add_right
    apply Nat.add_le_add
    · unfold formulaWithZeroPadding
      split
      · apply ha
      · exact Nat.zero_le _
    · unfold formulaWithZeroPadding
      split
      · apply hb
      · exact Nat.zero_le _
  simp only [Formula.operations]
  refine le_trans (Nat.add_le_add_left (Finset.sum_le_sum (fun i _ => h i)) (k.val+1)) ?_
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, convolutionCost]
  rw [show k.val + 1 + (k.val + 1) * (l + r + 1) = (k.val + 1) * (l + r + 2) by ring]
  exact Nat.mul_le_mul_right _ k.isLt

def expansionPowerCost (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => convolutionCost D (expansionPowerCost D j) 1

private theorem power_operations {D : ℕ} (a : JetFormulas D I)
    (ha : ∀ k, (a k).operations ≤ 1) (j : ℕ) (k : Fin (D+1)) :
    (formulaPower a j k).operations ≤ expansionPowerCost D j := by
  induction j generalizing k with
  | zero => exact le_rfl
  | succ j ih => exact multiply_operations _ _ ih ha k

def expansionCost (D : ℕ) :=
  D+1 + ∑ j ∈ Finset.range (D+1), (expansionPowerCost D j + 1)

private theorem expand_operations {D : ℕ} (a : Fin (D+1) → I) (op : Expansion)
    (c : ℝ) (k : Fin (D+1)) :
    (formulaExpand op c (fun t => .read (a t)) k).operations ≤ expansionCost D := by
  rw [formulaExpand, Formula.sumRange_operations]
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro j _
  simp only [Formula.operations, zero_add]
  apply Nat.add_le_add_right
  apply power_operations
  intro; exact le_rfl

/-- Uniform constant independent of the base, line and number of registers. -/
def perInstruction (D : ℕ) := 1 + convolutionCost D 0 0 + expansionCost D +
  convolutionCost D 0 (expansionCost D)

private theorem instruction_cost {n D : ℕ} (b : X → ℝ) (c : Fin n → ℝ)
    (g : Instruction X n) (k : Fin (D+1)) :
    (instructionFormulas b c g k).operations ≤ perInstruction D * g.toGate.arithmeticCost := by
  cases g with
  | input i => simp [instructionFormulas]; split_ifs <;> exact Nat.zero_le _
  | constant a => exact Nat.zero_le _
  | add i j | sub i j =>
    change 1 ≤ perInstruction D * 1
    unfold perInstruction
    omega
  | mul i j =>
    apply le_trans (b := convolutionCost D 0 0)
    · rw [instructionFormulas]
      apply multiply_operations <;> intro <;> exact le_rfl
    · simp only [Instruction.toGate, Gate.arithmeticCost, mul_one, perInstruction]; omega
  | div i j =>
    apply le_trans (b := convolutionCost D 0 (expansionCost D))
    · rw [instructionFormulas]
      apply multiply_operations
      · intro; exact le_rfl
      · exact expand_operations _ _ _
    · simp only [Instruction.toGate, Gate.arithmeticCost, mul_one, perInstruction]; omega
  | exp i | log i =>
    apply le_trans (b := expansionCost D)
    · exact expand_operations _ _ _ _
    · simp only [Instruction.toGate, Gate.arithmeticCost, mul_one, perInstruction]; omega

def jetCost (D : ℕ) := (D + 1) * perInstruction D

theorem emittedOperations_le {n : ℕ} (D : ℕ) (b : X → ℝ) (P : Source X n) :
    emittedOperations D b P ≤ jetCost D * P.toProgram.arithmeticCount := by
  induction P with
  | empty => exact Nat.zero_le _
  | push prev g ih =>
    rw [emittedOperations, Source.toProgram, Program.arithmeticCount, Nat.mul_add]
    apply Nat.add_le_add ih
    refine le_trans (Finset.sum_le_sum (fun k _ => instruction_cost b (prev.toProgram.eval b) g k)) ?_
    simp [jetCost, Nat.mul_assoc]

end

end MatrixComplexity.ExactPolynomialAttention.JetCircuit
