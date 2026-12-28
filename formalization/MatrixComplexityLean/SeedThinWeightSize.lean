import MatrixComplexityLean.SeedThinGrid
import MatrixComplexityLean.SeedThinBasis

/-! # Uniform bit budgets for the integer values of all interpolation functions -/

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
variable [Fintype I] [Fintype J] (L : J ↪ I) (B : X ↪ (J → Fin r))

def Short (l : ℕ) (x : ℝ) := ∃ a : ℕ, a < 2^l ∧ x = a

theorem Short.product (s : Finset J) (u : J → ℝ) (h : ∀ j, Short l (u j)) :
    Short (l*s.card+1) (∏ j ∈ s, u j) := by
  choose a ha he using h
  refine ⟨∏ j ∈ s, a j,?_,by simp [he]⟩
  have hb : ∏ j ∈ s, a j ≤ ∏ _j ∈ s, 2^l :=
    Finset.prod_le_prod' fun j _ => (ha j).le
  rw [Finset.prod_const,← pow_mul] at hb
  exact hb.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem Short.mono {t : ℝ} (h : Short n t) (hn : n ≤ m) : Short m t := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a,ha.trans_le (Nat.pow_le_pow_right (by decide) hn),he⟩

theorem short_factor {x : ℝ} (h : Short l x) (j : Fin r) :
    Short ((l+r+1)*r+1) (factor j x) := by
  obtain ⟨a,ha,rfl⟩ := h
  refine (Short.product (l:=l+r+1) (Finset.univ.erase j)
    (fun i => (a:ℝ)+i.val) ?_).mono ?_
  swap
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by simpa using
      (Finset.card_le_univ (Finset.univ.erase j)))) _
  intro i
  refine ⟨a+i.val,?_,by simp⟩
  have hi := i.isLt.trans (Nat.lt_two_pow_self (n:=r))
  have h₁ := ha.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right l r))
  have h₂ := hi.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left r l))
  rw [pow_succ]; omega

def width (l r h : ℕ) := ((l+r+1)*r+1)*h+1

theorem short_weight {x : I → ℝ} (h : ∀ i, Short l (x i)) (k : X) :
    Short (width l r (size J)) (weight L B x k) :=
  Short.product _ _ (fun j => short_factor (h (L j)) (B k j))

theorem small_points [Fintype A] (d : I → ℕ) (E : Fin n ≃ I) (N : Nodes A) (s : A) (i : I) :
    Short (bits (size A)) (points d E N s i) := ⟨_,N.lt _ _,rfl⟩

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
