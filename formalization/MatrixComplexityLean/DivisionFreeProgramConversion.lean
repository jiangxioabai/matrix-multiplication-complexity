import MatrixComplexityLean.ArithmeticCircuitDivisionFree
import MatrixComplexityLean.CircuitLowerBounds

/-!
# Converting division-free register programs

The multiplication compiler and the verification compiler use different
syntax for input registers. Relabeling a division-free program preserves its
work and its values at every register.
-/

namespace MatrixComplexity.MatrixProductVerification.AnalyticRank

variable {I J : Type*}

private theorem Gate.exists_arithmeticGate {n : ℕ} (g : Gate (I ⊕ J) n) (h : g.DivisionFree) :
    ∃ q : ArithmeticCircuits.Gate ℝ I J n, q.arithmeticCost = g.arithmeticCost ∧
      ∀ (x : I → ℝ) (y : J → ℝ) (r : Fin n → ℝ),
        q.runWith (RingHom.id ℝ) x y (· + ·) (· - ·) (· * ·) r =
          g.runWith id (Sum.elim x y) (· + ·) (· - ·) Unary.value Binary.value r := by
  cases g with
  | constant c => exact ⟨.constant c, rfl, fun _ _ _ => rfl⟩
  | input loc =>
    cases loc with
    | inl i => exact ⟨.left i, rfl, fun _ _ _ => rfl⟩
    | inr j => exact ⟨.right j, rfl, fun _ _ _ => rfl⟩
  | add l r => exact ⟨.add l r, rfl, fun _ _ _ => rfl⟩
  | sub l r => exact ⟨.sub l r, rfl, fun _ _ _ => rfl⟩
  | unary _ _ => exact False.elim h
  | binary op l r =>
    change op = Binary.mul at h
    subst op
    exact ⟨.mul l r, rfl, fun _ _ _ => rfl⟩

/-- Every real division-free program with two input blocks gives an
arithmetic program with the same register layout, work, and evaluation. -/
theorem Program.exists_arithmeticProgram {n : ℕ} (P : Program (I ⊕ J) n)
    (h : P.DivisionFree) :
    ∃ Q : ArithmeticCircuits.Program ℝ I J n,
      Q.arithmeticCost = P.arithmeticCount ∧
      ∀ (x : I → ℝ) (y : J → ℝ) (i : Fin n),
        Q.eval (RingHom.id ℝ) x y i = P.eval (Sum.elim x y) i := by
  induction P with
  | empty => exact ⟨.empty, rfl, fun _ _ i => Fin.elim0 i⟩
  | push P g ih =>
    obtain ⟨Q, hQcost, hQeval⟩ := ih h.1
    obtain ⟨q, hqcost, hqeval⟩ := g.exists_arithmeticGate h.2
    refine ⟨Q.push q, ?_, ?_⟩
    · simp only [ArithmeticCircuits.Program.arithmeticCost, Program.arithmeticCount, hQcost, hqcost]
    · intro x y i
      refine Fin.cases ?_ (hQeval x y) i
      simp only [Program.eval, Program.runWith, ArithmeticCircuits.Program.eval,
        ArithmeticCircuits.Program.runWith, Fin.cons_zero]
      change q.runWith (RingHom.id ℝ) x y (· + ·) (· - ·) (· * ·)
          (Q.eval (RingHom.id ℝ) x y) =
        g.runWith id (Sum.elim x y) (· + ·) (· - ·) Unary.value Binary.value
          (P.eval (Sum.elim x y))
      rw [funext (hQeval x y)]
      exact hqeval x y _

end MatrixComplexity.MatrixProductVerification.AnalyticRank
