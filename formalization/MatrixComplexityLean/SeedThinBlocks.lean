import MatrixComplexityLean.SeedThinWeightSize
import MatrixComplexityLean.SeedLinearTests

/-! # The two scalar identities and a block layout for the outer compression -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Thin
open Construction
abbrev Triple (p d : ℕ) := XYZ p d p → ℝ
abbrev Layout (p a r : ℕ) := Fin a × Fin r ≃ Fin p

def lhs (x : Triple p d) (i : Fin p) (k : Fin d) := x (.inl (.inl (i,k)))
def rhs (x : Triple p d) (k : Fin d) (j : Fin p) := x (.inl (.inr (k,j)))
def mul (x : Triple p d) := prodVal (factors x)
def packed (l : Fin p → Fin d → ℝ) (r : Fin d → Fin p → ℝ)
    (c : Zed p p → ℝ) : Triple p d := Sum.elim
  (Sum.elim (fun z => l z.1 z.2) (fun z => r z.1 z.2)) c

theorem mul_eq (x : Triple p d) (i j : Fin p) :
    mul x (i,j) = ∑ k, lhs x i k * rhs x k j := rfl

theorem forces (x : Triple p d) (hc : dp (claim x) (claim x) = dp (mul x) (mul x))
    (he : dp (errorOf x) (mul x) = 0) : Correct x := by
  have hh : dp (errorOf x) (errorOf x) ≤ 0 := by
    change dp (claim x - mul x) (claim x - mul x) ≤ 0
    rw [dp_sub,dp_comm (claim x) (claim x - mul x),dp_sub,dp_comm (mul x) (claim x - mul x)]
    change dp (claim x) (claim x) - dp (mul x) (claim x) - dp (errorOf x) (mul x) ≤ 0
    change dp (claim x - mul x) (mul x) = 0 at he
    rw [dp_sub,dp_comm (claim x) (mul x)] at he
    change dp (claim x) (claim x) - dp (mul x) (claim x) -
      dp (claim x - mul x) (mul x) ≤ 0
    rw [dp_sub,dp_comm (claim x) (mul x)]
    linarith
  exact (error_zero x).mpr (Link.definite hh)

variable (L : Layout p a r) (x : Triple p d) (f g : Fin a → ℝ)

def mix (L : Layout p a r) (c : Zed p p → ℝ) (f g : Fin a → ℝ) (z : Zed r r) :=
  ∑ i, ∑ j, (f i*g j)*c (L (i,z.1),L (j,z.2))

def outer : Triple r d :=
  packed (fun i k => ∑ l, f l * lhs x (L (l,i)) k)
    (fun k j => ∑ l, g l * rhs x k (L (l,j))) (mix L (claim x) f g)

theorem product_outer : mul (outer L x f g) = mix L (mul x) f g := by
  funext ⟨i,j⟩
  change (∑ k, (∑ t, f t * lhs x (L (t,i)) k)*(∑ t, g t * rhs x k (L (t,j)))) =
    ∑ t, ∑ l, (f t*g l)*∑ k, lhs x (L (t,i)) k*rhs x k (L (l,j))
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem outer_true (h : Correct x) : Correct (outer L x f g) := by
  change mix L (claim x) f g = mul (outer L x f g)
  rw [product_outer,show claim x = mul x from h]

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
