import MatrixComplexityLean.VerificationModel
import MatrixComplexityLean.VerificationUpperBound

/-!
# The verifier upper bound in the arithmetic decision tree model

A division-free circuit can be put in front of a comparison tree with
the same register order and scalar cost. The one-comparison upper bound
therefore belongs to the same model as the frozen-path lower bound.
-/

namespace MatrixComplexity.MatrixProductVerification

noncomputable section

open AnalyticRank BilinearAlgorithms

variable {I J : Type*}

private def arithmeticGate {n : ℕ} : ArithmeticCircuits.Gate ℝ I J n → Gate (I ⊕ J) n
  | .constant c => .constant c
  | .left i => .input (.inl i)
  | .right j => .input (.inr j)
  | .add l r => .add l r
  | .sub l r => .sub l r
  | .mul l r => .binary Binary.mul l r

private def arithmeticProgram {n : ℕ} : ArithmeticCircuits.Program ℝ I J n → Program (I ⊕ J) n
  | .empty => .empty
  | .push prev gate => (arithmeticProgram prev).push (arithmeticGate gate)

private theorem arithmeticProgram_eval {n : ℕ} (P : ArithmeticCircuits.Program ℝ I J n)
    (x : I → ℝ) (y : J → ℝ) (i : Fin n) :
    (arithmeticProgram P).eval (Sum.elim x y) i =
      P.eval (RingHom.id ℝ) x y i := by
  induction P with
  | empty => exact Fin.elim0 i
  | push prev gate ih =>
    refine Fin.cases ?_ ih i
    simp only [arithmeticProgram, Program.eval, Program.runWith, ArithmeticCircuits.Program.eval,
      ArithmeticCircuits.Program.runWith, Fin.cons_zero]
    change (arithmeticGate gate).runWith id (Sum.elim x y) (· + ·) (· - ·)
        Unary.value Binary.value ((arithmeticProgram prev).eval (Sum.elim x y)) =
      gate.runWith (RingHom.id ℝ) x y (· + ·) (· - ·) (· * ·)
        (prev.eval (RingHom.id ℝ) x y)
    cases gate <;> simp [arithmeticGate, Gate.runWith, ArithmeticCircuits.Gate.runWith, Binary.mul, ih]

private theorem arithmeticProgram_regular {n : ℕ} (P : ArithmeticCircuits.Program ℝ I J n)
    (values : (I ⊕ J) → ℝ) : (arithmeticProgram P).StandardRegularAt values := by
  induction P with
  | empty => trivial
  | push prev gate ih =>
    cases gate <;> simp [arithmeticProgram, arithmeticGate, Program.StandardRegularAt, ih]

private def prependCircuit {n : ℕ} : ArithmeticCircuits.Program ℝ I J n →
    ArithmeticDecisionTree (I ⊕ J) n → ArithmeticDecisionTree (I ⊕ J) 0
  | .empty, next => next
  | .push prev gate, next => prependCircuit prev (.step (arithmeticGate gate) next)

private theorem prependCircuit_accepts {n : ℕ} (P : ArithmeticCircuits.Program ℝ I J n)
    (next : ArithmeticDecisionTree (I ⊕ J) n) (values : (I ⊕ J) → ℝ) :
    (prependCircuit P next).accepts .empty values ↔ next.accepts (arithmeticProgram P) values := by
  induction P with
  | empty => rfl
  | push prev gate ih => exact ih (.step (arithmeticGate gate) next)

private theorem prependCircuit_maximumCost {n : ℕ} (P : ArithmeticCircuits.Program ℝ I J n)
    (next : ArithmeticDecisionTree (I ⊕ J) n) :
    (prependCircuit P next).maximumCost = P.arithmeticCost + next.maximumCost := by
  induction P with
  | empty => simp [prependCircuit, ArithmeticCircuits.Program.arithmeticCost]
  | push prev gate ih =>
    rw [prependCircuit, ih]
    cases gate <;>
      simp only [arithmeticGate, ArithmeticDecisionTree.maximumCost,
        ArithmeticCircuits.Program.arithmeticCost, ArithmeticCircuits.Gate.arithmeticCost] <;>
      omega

private theorem prependCircuit_comparisonBound {n : ℕ} (P : ArithmeticCircuits.Program ℝ I J n)
    (next : ArithmeticDecisionTree (I ⊕ J) n) :
    (prependCircuit P next).comparisonBound = next.comparisonBound := by
  induction P with
  | empty => rfl
  | push prev gate ih => exact ih (.step (arithmeticGate gate) next)

private def finishOneComparison {X : Type*} {n : ℕ} (test : Fin n) : ArithmeticDecisionTree X n :=
  .step (.constant 0) (.compare test.succ 0 .reject .accept .reject)

private theorem finishOneComparison_accepts {n : ℕ} (P : ArithmeticCircuits.Program ℝ I J n)
    (test : Fin n) (x : I → ℝ) (y : J → ℝ) :
    (finishOneComparison test).accepts (arithmeticProgram P) (Sum.elim x y) ↔
      P.eval (RingHom.id ℝ) x y test = 0 := by
  let augmented := (arithmeticProgram P).push (Gate.constant 0)
  have hreg : augmented.StandardRegularAt (Sum.elim x y) :=
    ⟨arithmeticProgram_regular P (Sum.elim x y), trivial⟩
  have htest : augmented.eval (Sum.elim x y) test.succ = P.eval (RingHom.id ℝ) x y test :=
    arithmeticProgram_eval P x y test
  have hzero : augmented.eval (Sum.elim x y) 0 = 0 := rfl
  change (augmented.eval (Sum.elim x y) test.succ - augmented.eval (Sum.elim x y) 0 < 0 ∧ False) ∨
      (augmented.eval (Sum.elim x y) test.succ - augmented.eval (Sum.elim x y) 0 = 0 ∧
        augmented.StandardRegularAt (Sum.elim x y)) ∨
      (0 < augmented.eval (Sum.elim x y) test.succ - augmented.eval (Sum.elim x y) 0 ∧ False) ↔ _
  simp [hreg, htest, hzero]

private theorem prependCircuit_allPaths {n : ℕ} (P : ArithmeticCircuits.Program ℝ I J n)
    (next : ArithmeticDecisionTree (I ⊕ J) n) :
    (prependCircuit P next).allPaths .empty [] = next.allPaths (arithmeticProgram P) [] := by
  induction P with
  | empty => rfl
  | push prev gate ih => exact ih (.step (arithmeticGate gate) next)

private theorem prependCircuit_legal {n : ℕ} (P : ArithmeticCircuits.Program ℝ I J n)
    (test : Fin n) (M : VerifierModel) :
    (prependCircuit P (finishOneComparison test)).Legal M := by
  have hprim : (arithmeticProgram P).UsesPrimitives Set.univ M.primitives := by
    clear test
    induction P with
    | empty => trivial
    | push prev g ih =>
      cases g <;> simp [arithmeticProgram,arithmeticGate,Program.UsesPrimitives,ih]
  unfold ArithmeticDecisionTree.Legal
  rw [prependCircuit_allPaths]
  let R := (arithmeticProgram P).push (Gate.constant 0)
  have hprim' : R.UsesPrimitives Set.univ M.primitives := ⟨hprim,Set.mem_univ _⟩
  constructor
  · intro p hp
    simp only [finishOneComparison,ArithmeticDecisionTree.allPaths,List.map_nil,List.mem_append,
      List.mem_singleton] at hp
    rcases hp with (rfl|rfl)|rfl <;> exact hprim'
  · intro q
    have hreg : R.StandardRegularAt q := ⟨arithmeticProgram_regular P q,trivial⟩
    have hs (s : PathSign) (h : s.holds (R.eval q test.succ - R.eval q 0)) :
        (ArithmeticPath.mk _ R [⟨test.succ,0,s⟩]).realized q :=
      ⟨hreg, by simpa only [List.forall_mem_singleton,PathTest.difference] using h⟩
    simp only [finishOneComparison,ArithmeticDecisionTree.allPaths,List.map_nil,List.mem_append,
      List.mem_singleton,or_and_right,exists_or,exists_eq_left]
    exact (lt_trichotomy (R.eval q test.succ - R.eval q 0) 0).elim
      (fun h => Or.inl (Or.inl (hs .negative h))) (fun h => h.elim
        (fun e => Or.inl (Or.inr (hs .zero e))) (fun p => Or.inr (hs .positive p)))

/-- The upper bound uses one comparison in the same finite decision tree
model used for the accepting-path lower bound. -/
theorem exists_legal_arithmeticDecisionTree_verifier {m k p n : ℕ}
    (P : ArithmeticCircuits.MatrixProgram ℝ m k p n) (out : Fin m → Fin p → Fin n)
    (hcorrect : ∀ (A : Mat m k ℝ) (B : Mat k p ℝ) i j,
      P.eval (RingHom.id ℝ) (fun a => A a.1 a.2) (fun b => B b.1 b.2) (out i j) =
        (A * B) i j) :
    ∃ T : ArithmeticDecisionTree ((Fin m × Fin k) ⊕
        ((Fin k × Fin p) ⊕ (Fin m × Fin p))) 0,
      T.maximumCost = P.arithmeticCost + 3 * (m * p) + 1 ∧ T.comparisonBound = 1 ∧
      (∀ M, T.Legal M) ∧
      ∀ (A : Mat m k ℝ) (B : Mat k p ℝ) (C : Mat m p ℝ),
        T.accepts .empty (Sum.elim (fun i => A i.1 i.2)
          (Sum.elim (fun j => B j.1 j.2) (fun l => C l.1 l.2))) ↔ A * B = C := by
  obtain ⟨_, Q, test, hcost, haccept⟩ := exists_single_comparison_verifier P out hcorrect
  refine ⟨prependCircuit Q (finishOneComparison test), ?_, ?_, prependCircuit_legal Q test, ?_⟩
  · rw [prependCircuit_maximumCost, hcost]
    rfl
  · rw [prependCircuit_comparisonBound]
    rfl
  · intro A B C
    rw [prependCircuit_accepts, finishOneComparison_accepts]
    exact haccept A B C

/-- The upper bound uses one comparison in the same finite decision tree
model used for the accepting-path lower bound. -/
theorem exists_arithmeticDecisionTree_verifier {m k p n : ℕ}
    (P : ArithmeticCircuits.MatrixProgram ℝ m k p n) (out : Fin m → Fin p → Fin n)
    (hcorrect : ∀ (A : Mat m k ℝ) (B : Mat k p ℝ) i j,
      P.eval (RingHom.id ℝ) (fun a => A a.1 a.2) (fun b => B b.1 b.2) (out i j) =
        (A * B) i j) :
    ∃ T : ArithmeticDecisionTree ((Fin m × Fin k) ⊕
        ((Fin k × Fin p) ⊕ (Fin m × Fin p))) 0,
      T.maximumCost = P.arithmeticCost + 3 * (m * p) + 1 ∧ T.comparisonBound = 1 ∧
      ∀ (A : Mat m k ℝ) (B : Mat k p ℝ) (C : Mat m p ℝ),
        T.accepts .empty (Sum.elim (fun i => A i.1 i.2)
          (Sum.elim (fun j => B j.1 j.2) (fun l => C l.1 l.2))) ↔ A * B = C := by
  obtain ⟨T,hc,ht,_,hv⟩ := exists_legal_arithmeticDecisionTree_verifier P out hcorrect
  exact ⟨T,hc,ht,hv⟩

end

end MatrixComplexity.MatrixProductVerification
