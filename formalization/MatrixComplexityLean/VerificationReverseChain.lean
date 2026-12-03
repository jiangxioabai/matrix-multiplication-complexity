import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Reverse differentiation with residual seeds

The tape stores a gate's differential at a fixed primal point. Its reverse
pass is the transpose of the tangent pass, including duplicate parents and
repeated loads of the same input. An equality residual seeds its two parents
with opposite weights, so the gradient of the potential does not require
computing its squares.
-/

namespace MatrixComplexity.MatrixProductVerification.ReverseChain

open scoped BigOperators

variable {K X : Type*} [CommRing K]

/-- First-order dependence of a scalar gate on its earlier registers.
The coefficients are the local first partial derivatives. -/
inductive Step (K X : Type*) (n : ℕ) where
  | constant
  | input (x : X)
  | unary (a : Fin n) (da : K)
  | binary (a b : Fin n) (da db : K)

inductive Tape (K X : Type*) : ℕ → Type _ where
  | empty : Tape K X 0
  | push {n : ℕ} (prev : Tape K X n) (step : Step K X n) : Tape K X (n + 1)

def Step.tangent {n : ℕ} (step : Step K X n) (input : X → K) (values : Fin n → K) : K :=
  match step with
  | .constant => 0
  | .input x => input x
  | .unary a da => da * values a
  | .binary a b da db => da * values a + db * values b

def Tape.tangents : {n : ℕ} → Tape K X n → (X → K) → Fin n → K
  | _, .empty, _ => Fin.elim0
  | _, .push prev step, input =>
      let d := prev.tangents input
      Fin.cons (step.tangent input d) d

/-- Add a single contribution to a register or input adjoint. -/
def accumulate {I : Type*} [DecidableEq I]
    (w : I → K) (target : I) (value : K) : I → K :=
  fun i => w i + if i = target then value else 0

def dot {I : Type*} [Fintype I] (w d : I → K) : K :=
  ∑ i, w i * d i

theorem dot_accumulate {I : Type*} [Fintype I] [DecidableEq I]
    (w d : I → K) (target : I) (value : K) :
    dot (accumulate w target value) d = dot w d + value * d target := by
  unfold dot accumulate
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single target]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- Process registers backwards, routing the contribution of an input load
to its input coordinate. Both parent contributions are retained when a gate
uses the same parent twice. -/
def Tape.reverse [DecidableEq X] : {n : ℕ} → Tape K X n → (Fin n → K) → X → K
  | _, .empty, _ => 0
  | _, .push prev step, w =>
      let old := fun i => w i.succ
      match step with
      | .constant => prev.reverse old
      | .input x => accumulate (prev.reverse old) x (w 0)
      | .unary a da => prev.reverse (accumulate old a (w 0 * da))
      | .binary a b da db =>
          prev.reverse (accumulate (accumulate old a (w 0 * da)) b (w 0 * db))

/-- The reverse pass represents the same linear functional on the input
directions as seeding the tangent of each register with its adjoint. -/
theorem Tape.dot_reverse [Fintype X] [DecidableEq X] {n : ℕ} (tape : Tape K X n)
    (w : Fin n → K) (input : X → K) :
    dot (tape.reverse w) input = dot w (tape.tangents input) := by
  induction tape with
  | empty => simp [Tape.reverse, dot]
  | @push n prev step ih =>
    have hl : dot w ((prev.push step).tangents input) =
        w 0 * step.tangent input (prev.tangents input) +
          dot (fun i : Fin n => w i.succ) (prev.tangents input) := by
      unfold dot
      rw [Fin.sum_univ_succ]
      rfl
    rw [hl]
    cases step <;> simp only [Tape.reverse, Step.tangent, dot_accumulate, ih] <;> ring

/-- Reverse seeds for a list of equality tests. Each test contributes its
residual to the first operand and the negative residual to the second. -/
def seed {n : ℕ} (primal : Fin n → K) : List (Fin n × Fin n) → Fin n → K
  | [] => 0
  | e :: rest =>
      let residual := primal e.1 - primal e.2
      accumulate (accumulate (seed primal rest) e.1 residual) e.2 (-residual)

def residualDerivative {n : ℕ} (primal tangent : Fin n → K)
    (tests : List (Fin n × Fin n)) : K :=
  (tests.map fun e => (primal e.1 - primal e.2) * (tangent e.1 - tangent e.2)).sum

theorem dot_seed {n : ℕ} (primal tangent : Fin n → K) (tests : List (Fin n × Fin n)) :
    dot (seed primal tests) tangent = residualDerivative primal tangent tests := by
  induction tests with
  | nil => simp [seed, dot, residualDerivative]
  | cons e tests ih =>
    simp only [seed, dot_accumulate, ih, residualDerivative, List.map_cons, List.sum_cons]
    ring

/-- The exact reverse computation for the gradient seeds of the potential. -/
theorem Tape.dot_reverse_seed [Fintype X] [DecidableEq X] {n : ℕ} (tape : Tape K X n)
    (primal : Fin n → K) (input : X → K) (tests : List (Fin n × Fin n)) :
    dot (tape.reverse (seed primal tests)) input =
      residualDerivative primal (tape.tangents input) tests := by
  rw [tape.dot_reverse, dot_seed]

end MatrixComplexity.MatrixProductVerification.ReverseChain
