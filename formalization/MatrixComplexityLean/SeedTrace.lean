import MatrixComplexityLean.SeedProgram

/-! # Execution and the triangular equations -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Straight

variable [Field F] {T : Type} [Fintype T]
variable (S : Straight F I T m) (σ : F →+* K) (o : Alphabet K)

def regs (x : I → K) (i : Fin m) : K :=
  S.step σ o i (Sum.elim x (fun j => if h : j < i then regs x j else 0))
termination_by i

def run (x : I → K) := Sum.elim x (S.regs σ o x)

def valid (x : I → K) := ∀ i, S.good σ o i (S.run σ o x)

def res (x : I → K) := S.outputs σ (S.run σ o x)

def Before (i : Fin m) (x y : Reg I m → K) :=
  (∀ a, x (.inl a) = y (.inl a)) ∧ (∀ j < i, x (.inr j) = y (.inr j))

variable {σ}
theorem row_before {i : Fin m} {r : Row F (Reg I m)} {x y : Reg I m → K}
    (hr : ∀ j, i ≤ j → r.wt (.inr j) = 0) (h : Before i x y) :
    r.lin σ x = r.lin σ y := by
  apply Finset.sum_congr rfl
  rintro (a|j) _
  · rw [h.1]
  · by_cases e : j < i
    · rw [h.2 _ e]
    · simp [Function.comp_apply,hr j (not_lt.mp e)]

variable (σ)
theorem gate_before {i : Fin m} {x y : Reg I m → K} (h : Before i x y) :
    (S.gate i).left.lin σ x = (S.gate i).left.lin σ y ∧
    (S.gate i).right.lin σ x = (S.gate i).right.lin σ y :=
  ⟨row_before (fun j h => (S.prior i j h).1) h,row_before (fun j h => (S.prior i j h).2) h⟩

theorem step_before {i : Fin m} {x y : Reg I m → K} (h : Before i x y) :
    S.step σ o i x = S.step σ o i y := by
  simp only [step,Row.app,(S.gate_before σ h).1,(S.gate_before σ h).2]

@[simp] theorem raw (x : I → K) (a : I) : S.run σ o x (.inl a) = x a := rfl

theorem out (x : I → K) (i : Fin m) : S.run σ o x (.inr i) = S.step σ o i (S.run σ o x) := by
  change S.regs σ o x i = _
  rw [regs]
  exact S.step_before σ o ⟨fun _ => rfl,fun j hj => by simp [hj,run]⟩

theorem run_unique (x : I → K) (y : Reg I m → K)
    (h : Inputs I m K y = x) (hr : ∀ i, y (.inr i) = S.step σ o i y) :
    y = S.run σ o x := by
  have h0 : ∀ a, y (.inl a) = S.run σ o x (.inl a) := fun a => congrFun h a
  funext j
  cases j with
  | inl a => exact h0 a
  | inr i =>
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [hr,S.out]
      exact S.step_before σ o ⟨h0,ih⟩

theorem sub_rows (y z : Reg I m → K) :
    S.R σ (y-z) = S.outputs σ y - S.outputs σ z := by
  funext t
  change (S.test t).lin σ (y-z) = (S.test t).app σ y - (S.test t).app σ z
  simp [Row.app]

end Straight

end MatrixComplexity.LimitedRandomness
