import MatrixComplexityLean.ArithmeticCircuits
import MatrixComplexityLean.ArithmeticCircuitDivision
import MatrixComplexityLean.TensorRank

/-! Finite operation-count lower bounds from matrix tensor flattenings. -/

namespace MatrixComplexity.ArithmeticCircuits

open BilinearAlgorithms

variable {K ι κ : Type*}

/-- Input and constant loads are free, and arithmetic gates each cost one. -/
def Gate.arithmeticCost {n : ℕ} : Gate K ι κ n → ℕ
  | .constant _ | .left _ | .right _ => 0
  | .add _ _ | .sub _ _ | .mul _ _ => 1

def Program.arithmeticCost {n : ℕ} : Program K ι κ n → ℕ
  | .empty => 0
  | .push P g => P.arithmeticCost + g.arithmeticCost

theorem Program.multiplications_le_arithmeticCost {n : ℕ} (P : Program K ι κ n) :
    P.multiplications ≤ P.arithmeticCost := by
  induction P with
  | empty => rfl
  | push prev gate ih =>
    cases gate <;> simp only [Program.multiplications, Program.arithmeticCost,
      Gate.arithmeticCost] <;> omega

/-- Combining the circuit-to-rank result with the first-input flattening
forces at least half as many multiplications as first-input coordinates. -/
theorem matrix_multiplications_ge_half_left_dimension [Field K] [Infinite K]
    {m k p n : ℕ} (P : MatrixProgram K m k p n)
    (out : Fin m → Fin p → Fin n) (hp : 0 < p)
    (correct : ∀ (A : Mat m k K) (B : Mat k p K) i j,
      P.eval (RingHom.id K) (fun u => A u.1 u.2) (fun v => B v.1 v.2) (out i j) =
        (A * B) i j) :
    m * k ≤ 2 * P.multiplications :=
  matrixProductPairing_rank_lower_bound hp (matrixProductPairing_rankAtMost_of_correct P out correct)

theorem matrix_arithmeticCost_ge_half_left_dimension [Field K] [Infinite K]
    {m k p n : ℕ} (P : MatrixProgram K m k p n)
    (out : Fin m → Fin p → Fin n) (hp : 0 < p)
    (correct : ∀ (A : Mat m k K) (B : Mat k p K) i j,
      P.eval (RingHom.id K) (fun u => A u.1 u.2) (fun v => B v.1 v.2) (out i j) =
        (A * B) i j) :
    m * k ≤ 2 * P.arithmeticCost :=
  (matrix_multiplications_ge_half_left_dimension P out hp correct).trans
    (Nat.mul_le_mul_left 2 P.multiplications_le_arithmeticCost)

end MatrixComplexity.ArithmeticCircuits

namespace MatrixComplexity.ArithmeticCircuitDivision

open BilinearAlgorithms

/-- The same flattening lower bound applies to multiplication and division
gates counted together at a regular base point. -/
theorem matrix_products_ge_half_left_dimension {K : Type*} [Field K]
    {m k p n : ℕ} (P : MatrixProgram K m k p n)
    (out : Fin m → Fin p → Fin n) (hp : 0 < p)
    (A₀ : Mat m k K) (B₀ : Mat k p K) (regular : P.RegularAt A₀ B₀)
    (correct : ∀ A B i j, let v := P.evalRational A₀ A B₀ B (out i j)
      v.num = matrixProductAlong A₀ A B₀ B i j * v.den) :
    m * k ≤ 2 * P.products :=
  matrixProductPairing_rank_lower_bound hp
    (matrixProductPairing_rankAtMost_of_symbolic_correct P out A₀ B₀ regular correct)

end MatrixComplexity.ArithmeticCircuitDivision
