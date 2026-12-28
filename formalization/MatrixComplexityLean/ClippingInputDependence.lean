import MatrixComplexityLean.ClippingTreePaths
import Mathlib.Data.Finset.Option

/-!
# Input dependence with free input loads

Each arithmetic instruction can directly consume at most two input loads.
A selected output may itself be an input load. The union of those coordinates
supports the complete scalar evaluation and has cardinality at most `2s + 1`.
-/

namespace MatrixComplexity.PerExampleGradientClipping

open MatrixProductVerification.AnalyticRank

variable {X : Type*} {n : ℕ}

private def loadedCoordinate : Gate X n → Option X
  | .input a => some a
  | _ => none

/-- Which input coordinate, if any, the register directly loads. -/
def clippingDirectInput : {n : ℕ} → Program X n → Fin n → Option X
  | _, .empty => Fin.elim0
  | _, .push prev gate => Fin.cons (loadedCoordinate gate) (clippingDirectInput prev)

variable [DecidableEq X]

private def directOperands (P : Program X n) : Gate X n → Finset X
  | .constant _ | .input _ => ∅
  | .unary _ a => (clippingDirectInput P a).toFinset
  | .add a b | .sub a b | .binary _ a b =>
      (clippingDirectInput P a).toFinset ∪ (clippingDirectInput P b).toFinset

/-- Coordinates loaded directly into the operands of at least one arithmetic
gate in the program. Repeated loads of a coordinate count only once. -/
def clippingConsumedInputs : {n : ℕ} → Program X n → Finset X
  | _, .empty => ∅
  | _, .push prev gate => clippingConsumedInputs prev ∪ directOperands prev gate

/-- Input coordinates sufficient to evaluate the selected scalar output. -/
def clippingInputDependencies (P : Program X n) (out : Fin n) : Finset X :=
  clippingConsumedInputs P ∪ (clippingDirectInput P out).toFinset

private theorem directInput_card_le_one (P : Program X n) (out : Fin n) :
    (clippingDirectInput P out).toFinset.card ≤ 1 := by
  rw [Option.card_toFinset]
  cases clippingDirectInput P out <;> simp

private theorem directOperands_cost_le (P : Program X n) (gate : Gate X n) :
    (directOperands P gate).card + 2 * clippingProgramCost P ≤
      2 * clippingProgramCost (P.push gate) := by
  have hpair (a b : Fin n) :
      ((clippingDirectInput P a).toFinset ∪ (clippingDirectInput P b).toFinset).card ≤ 2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (directInput_card_le_one P a) (directInput_card_le_one P b))
  cases gate with
  | constant _ | input _ =>
    change 0 + 2 * clippingProgramCost P ≤ 2 * (clippingProgramCost P + 0)
    simp
  | unary _ a =>
    change (clippingDirectInput P a).toFinset.card + 2 * clippingProgramCost P ≤
      2 * (clippingProgramCost P + 1)
    have h := directInput_card_le_one P a
    omega
  | add a b | sub a b | binary _ a b =>
    change ((clippingDirectInput P a).toFinset ∪ (clippingDirectInput P b).toFinset).card +
      2 * clippingProgramCost P ≤ 2 * (clippingProgramCost P + 1)
    have h := hpair a b
    omega

theorem clippingConsumedInputs_card_le (P : Program X n) :
    (clippingConsumedInputs P).card ≤ 2 * clippingProgramCost P := by
  induction P with
  | empty => exact le_rfl
  | push prev gate ih =>
    change (clippingConsumedInputs prev ∪ directOperands prev gate).card ≤ _
    have hu := Finset.card_union_le (clippingConsumedInputs prev) (directOperands prev gate)
    have hg := directOperands_cost_le prev gate
    omega

theorem clippingInputDependencies_card_le (P : Program X n) (out : Fin n) :
    (clippingInputDependencies P out).card ≤ 2 * clippingProgramCost P + 1 :=
  (Finset.card_union_le _ _).trans
    (Nat.add_le_add (clippingConsumedInputs_card_le P) (directInput_card_le_one P out))

private theorem eval_eq_of_agree_consumed (P : Program X n) {x y : X → ℝ} :
    (∀ a ∈ clippingConsumedInputs P, x a = y a) →
    ∀ out : Fin n, (∀ a ∈ (clippingDirectInput P out).toFinset, x a = y a) →
      P.eval x out = P.eval y out := by
  induction P with
  | empty =>
    intro _ out
    exact Fin.elim0 out
  | push prev gate ih =>
    intro hconsumed out
    have hprev (a : X) (ha : a ∈ clippingConsumedInputs prev) : x a = y a :=
      hconsumed a (Finset.mem_union_left _ ha)
    have hoperand (i : Fin _) (hi : (clippingDirectInput prev i).toFinset ⊆ directOperands prev gate) :
        prev.eval x i = prev.eval y i :=
      ih hprev i (fun a ha => hconsumed a (Finset.mem_union_right _ (hi ha)))
    refine Fin.cases ?_ ?_ out
    · intro hread
      cases gate with
      | constant _ => rfl
      | input a => exact hread a (by simp [clippingDirectInput, loadedCoordinate])
      | add a b =>
        exact congrArg₂ (· + ·) (hoperand a Finset.subset_union_left) (hoperand b Finset.subset_union_right)
      | sub a b =>
        exact congrArg₂ (· - ·) (hoperand a Finset.subset_union_left) (hoperand b Finset.subset_union_right)
      | unary op a => exact congrArg op.value (hoperand a (fun _ h => h))
      | binary op a b =>
        exact congrArg₂ op.value (hoperand a Finset.subset_union_left) (hoperand b Finset.subset_union_right)
    · intro i hread
      have hread' : ∀ a ∈ (clippingDirectInput prev i).toFinset, x a = y a := by
        simpa only [clippingDirectInput, Fin.cons_succ] using hread
      simpa only [Program.eval, Program.runWith, Fin.cons_succ] using ih hprev i hread'

/-- Two inputs that agree on the collected coordinates give the same
selected output, including when the selected register directly loads an input. -/
theorem eval_eq_of_agree_clippingInputDependencies (P : Program X n) (out : Fin n) {x y : X → ℝ}
    (h : ∀ a ∈ clippingInputDependencies P out, x a = y a) : P.eval x out = P.eval y out :=
  eval_eq_of_agree_consumed P
    (fun a ha => h a (Finset.mem_union_left _ ha)) out (fun a ha => h a (Finset.mem_union_right _ ha))

/-- If changing a coordinate alone can change the target on the region of
correctness, that coordinate must be charged to the scalar program. -/
theorem clippingRequiredInputs_card_le (P : Program X n) (out : Fin n)
    (target : (X → ℝ) → ℝ) (U : Set (X → ℝ)) (required : Finset X)
    (hcorrect : ∀ x ∈ U, P.eval x out = target x)
    (hchanges : ∀ a ∈ required, ∃ x ∈ U, ∃ y ∈ U,
      (∀ b, b ≠ a → x b = y b) ∧ target x ≠ target y) :
    required.card ≤ 2 * clippingProgramCost P + 1 := by
  apply (Finset.card_le_card ?_).trans (clippingInputDependencies_card_le P out)
  intro a ha
  by_contra hmissing
  obtain ⟨x, hx, y, hy, hagree, hne⟩ := hchanges a ha
  have heq := eval_eq_of_agree_clippingInputDependencies P out
    (fun b hb => hagree b (fun hab => hmissing (hab ▸ hb)))
  exact hne ((hcorrect x hx).symm.trans (heq.trans (hcorrect y hy)))

/-- Direct input loads are projections on the full ambient space. -/
theorem eval_of_clippingDirectInput (P : Program X n) (out : Fin n) {a : X}
    (h : clippingDirectInput P out = some a) (x : X → ℝ) : P.eval x out = x a := by
  induction P with
  | empty => exact Fin.elim0 out
  | push prev gate ih =>
    revert h
    refine Fin.cases ?_ (fun i hi => ih i hi) out
    intro h
    cases gate <;> simp [clippingDirectInput, loadedCoordinate] at h
    subst a
    rfl

end MatrixComplexity.PerExampleGradientClipping
