import MatrixComplexityLean.SeedThreshold

/-! # Theorem C.1 from the simultaneous support bound, with unequal execution costs -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Accounting
open Deck Geometry

variable [Fintype A] {M N : A → ℕ} {H : Family A n n n M N}

theorem triangular (n : ℕ) : (∑ i ∈ Finset.range n, 2*(i+1)) = n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    ring

theorem quarter (n j : ℕ) (hj : j ≤ 2*n) : n*j ≤ 4*charge n j := by
  by_cases hn : n=0
  · simp [hn]
  have he : j*(n*(n+1)) ≤ 4*n*charge n j := by
    rw [← triangular,charge,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hp := Finset.mem_range.mp hi
    rcases le_total j (2+i) with h|h
    · rw [min_eq_left h]
      nlinarith [Nat.mul_le_mul_left j (show i+1 ≤ n by omega)]
    rw [min_eq_right h]
    nlinarith [Nat.mul_le_mul_right (i+1) hj]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hn)
  nlinarith

theorem square (W : SpaceV (Zed n n)) (h : charge n (width W) ≤ 2*m) :
    n*n*widthOf W ≤ 16*m^2 := by
  have h₁ : 4*widthOf W ≤ width W ^ 2 := by
    apply (Nat.mul_le_mul_left 4 (area W)).trans
    rw [width]
    rcases le_total (widthOf (cols W)) (widthOf (rows W)) with h|h <;>
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h <;> rw [ha] <;> nlinarith
  have h₂ : n*width W ≤ 8*m := by
    have hl : width W ≤ 2*n := by
      rw [width,two_mul]
      exact Nat.add_le_add (limits W).1 (limits W).2
    linarith [quarter n _ hl]
  have h₃ := Nat.mul_le_mul_left (n*n) h₁
  nlinarith [Nat.pow_le_pow_left h₂ 2]

theorem sum_square (top : Link.NoRetraction) (h : Family.Identifying H) :
    n^4 ≤ 16*∑ i, M i ^ 2 := by
  obtain ⟨W,hw,hc,_⟩ := support_sum top h
  rw [show n^4=n*n*(n*n) by ring]
  apply (Nat.mul_le_mul_left (n*n) hw).trans
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => square _ (hc i)

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
