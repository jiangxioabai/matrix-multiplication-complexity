import MatrixComplexityLean.SeedThinTerm

/-! # Grouping a small number of distinct real coefficients before scaling -/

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

def Colours (K : ℕ) (f : Fin r → X → ℝ) :=
  ∃ c : Fin K → ℝ, ∀ j x, ∃ i, f j x = c i

def Simple (K l : ℕ) (f : X → ℝ) :=
  ∃ (c : Fin K → ℝ) (g : Fin K → X → ℝ),
    (∀ i x, Short l (g i x)) ∧ ∀ x, f x = ∑ i, c i * g i x

theorem sum_short (t : Fin r → ℝ) (h : ∀ i, Short l (t i)) :
    Short (bits r + l) (∑ i, t i) := by
  choose a ha he using h
  have hs : ∑ i, a i ≤ ∑ _ : Fin r, 2^l := Finset.sum_le_sum fun i _ => (ha i).le
  simp at hs
  have ht : r < 2 ^ bits r := lt_of_le_of_lt (by omega : r ≤ 2*r) Nat.lt_log2_self
  refine ⟨_,hs.trans_lt ?_,by simp [he]⟩
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_right ht (by positivity)

theorem Colours.group {K : ℕ} {f : Fin r → X → ℝ} {h : Fin r → ℝ} (c : Colours K f)
    (hh : ∀ i, Short l (h i)) : Simple K (bits r + l) (blend h f) := by
  obtain ⟨v,hv⟩ := c
  choose k hk using hv
  let g (i : Fin K) (x : X) (j : Fin r) := if k j x = i then h j else 0
  refine ⟨v,fun i x => ∑ j, g i x j,?_,?_⟩
  · intro i x
    apply sum_short
    intro j
    unfold g
    split
    · exact hh _
    exact ⟨0,by positivity,by simp⟩
  intro x
  rw [blend]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin K))]
  exact Finset.sum_congr rfl fun j _ => by simp [g,mul_ite,hk,mul_comm]

theorem Simple.map {K : ℕ} {f : X → ℝ} (h : Simple K l f) (g : Y → X) :
    Simple K l (f ∘ g) := by
  obtain ⟨v,a,ha,he⟩ := h
  exact ⟨v,fun i y => a i (g y),fun _ _ => ha _ _,fun _ => he _⟩

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
