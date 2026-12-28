import MatrixComplexityLean.SeedPriceGrouping
import MatrixComplexityLean.SeedPriceProbe
import MatrixComplexityLean.SeedCompare
import MatrixComplexityLean.SeedBlockIdentity

/-! # An integer-coefficient product test with one multiplication per inner index -/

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
open Construction DeltaRule.RectangularRankPowerProgram Real
variable {R Z t c η : ℝ}

abbrev Pair (n l : ℕ) := Sample (Fin n) (Fin n) l
abbrev SignalN (n : ℕ) := Signal ℝ (XYZ n n n)
variable (w : Pair n l) (ρ : Rules ℝ)

def left (k : Fin n) : SignalN n :=
  fun x => ∑ i, vec w.2 i*x (.inl (.inl (i,k)))
def right (k : Fin n) : SignalN n :=
  fun x => ∑ j, vec w.1 j*x (.inl (.inr (k,j)))
def answer : SignalN n := fun x => dp (weightPair w) (claim x)
def joined : SignalN n := fun x => ∑ k, left w k x * right w k x

theorem value (x : XYZ n n n → ℝ) :
    dp (weightPair w) (errorOf x) = 0 ↔ answer w x = joined w x := by
  have he : dp (weightPair w) (prodVal (factors x)) = joined w x := by
    simp only [dp,prodVal,Finset.mul_sum]
    rw [Finset.sum_comm,joined]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Fintype.sum_prod_type,left,right,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [weightPair,factors]; ring
  rw [errorOf,dp_comm,dp_sub,dp_comm (claim x),dp_comm (prodVal _),he,sub_eq_zero]
  rfl

theorem can_left :
    Can ρ (start _ _) 0 (n*(n+Can.extra l)) (range (left w)) := by
  have h : ∀ k, Can ρ (start _ _) 0 (n+Can.extra l) {left w k} := by
    intro k
    simpa [size] using! Can.grouped (R:=ρ) Can.initial
      (fun (i : Fin n) (x : XYZ n n n → ℝ) => x (.inl (.inl (i,k))))
      (fun i => Or.inl ⟨_,rfl⟩) w.2
  simpa [size] using Can.array _ h

theorem can_right :
    Can ρ (start _ _) 0 (n*(n+Can.extra l)) (range (right w)) := by
  have h : ∀ k, Can ρ (start _ _) 0 (n+Can.extra l) {right w k} := by
    intro k
    simpa [size] using! Can.grouped (R:=ρ) Can.initial
      (fun (j : Fin n) (x : XYZ n n n → ℝ) => x (.inl (.inr (k,j))))
      (fun j => Or.inl ⟨_,rfl⟩) w.1
  simpa [size] using Can.array _ h

theorem can_answer :
    Can ρ (start _ _) 0 (n*n+Can.extra (l*l)) {answer w} := by
  let v (ij : Fin n × Fin n) : Fin (l*l) := ⟨(w.2 ij.1).val * (w.1 ij.2).val,
    Nat.mul_lt_mul'' (w.2 ij.1).isLt (w.1 ij.2).isLt⟩
  simpa [size,v] using! Can.grouped (R:=ρ) Can.initial
    (fun (i : Fin n × Fin n) (x : XYZ n n n → ℝ) => x (.inr i))
    (fun i => Or.inl ⟨_,rfl⟩) v

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
