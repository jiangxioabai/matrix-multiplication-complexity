import MatrixComplexityLean.SeedThinBlocks

/-! # Padding all three dimensions by constants with no extra instructions -/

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

def back (e : Fin a ↪ Fin b) (j : Fin b) : Option (Fin a) :=
  if h : j ∈ range e then some h.choose else none

@[simp] theorem back_eq (e : Fin a ↪ Fin b) (i : Fin a) : back e (e i) = some i := by
  have h := mem_range_self (f:=e) i
  rw [back,dif_pos h,e.injective h.choose_spec]

theorem back_away (e : Fin a ↪ Fin b) {j} (h : j ∉ range e) : back e j = none := by
  rw [back,dif_neg h]

variable (P : Fin p ↪ Fin n) (D : Fin d ↪ Fin m) (Q : Fin q ↪ Fin n)
  (x : XYZ p d q → ℝ)

def fill : Triple n m :=
  packed (fun i k => readTwo x (fun i k => .inl (.inl (i,k))) (back P i) (back D k))
    (fun k j => readTwo x (fun k j => .inl (.inr (k,j))) (back D k) (back Q j))
    (fun z => readTwo x (fun i j => .inr (i,j)) (back P z.1) (back Q z.2))

theorem present : LineBank (fill P D Q) ⊆ start ℝ (XYZ p d q) := by
  rintro _ ⟨(⟨i,k⟩|⟨k,j⟩)|⟨i,j⟩,rfl⟩ <;> exact access2 _ _ _

theorem at_pair (i : Fin p) (j : Fin q) :
    errorOf (fill P D Q x) (P i,Q j) = errorOf x (i,j) := by
  change readTwo x (fun i j => .inr (i,j)) (back P (P i)) (back Q (Q j)) -
    (∑ k, lhs (fill P D Q x) (P i) k * rhs (fill P D Q x) k (Q j)) =
    x (.inr (i,j)) - ∑ k, x (.inl (.inl (i,k))) * x (.inl (.inr (k,j)))
  rw [back_eq,back_eq]
  congr 1
  symm
  apply Fintype.sum_of_injective D D.injective
  · intro k hk
    simp [lhs,rhs,fill,packed,back_away D hk,readTwo]
  intro k
  simp [lhs,rhs,fill,packed,readTwo]

theorem fill_iff : Correct (fill P D Q x) ↔ Correct x := by
  rw [error_zero,error_zero]
  constructor
  · intro h
    funext ⟨i,j⟩
    rw [← at_pair P D Q x i j,h]; rfl
  intro h
  funext ⟨i,j⟩
  by_cases hi : i ∈ range P
  · obtain ⟨i,rfl⟩ := hi
    by_cases hj : j ∈ range Q
    · obtain ⟨j,rfl⟩ := hj
      rw [at_pair,h]; rfl
    simp [errorOf,claim,prodVal,factors,fill,packed,back_away _ hj,readTwo]
  simp [errorOf,claim,prodVal,factors,fill,packed,back_away _ hi,readTwo]

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
