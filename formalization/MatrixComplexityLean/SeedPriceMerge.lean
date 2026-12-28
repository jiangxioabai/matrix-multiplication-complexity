import MatrixComplexityLean.SeedFirstCriterion

/-! # Connecting two operand sets costs at most one unit -/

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
variable {C H : Finset (Finset I)} {s t : Finset I}
  {U : Set (I → ℝ)} {P Q : Bank ℝ I} {f g : Signal ℝ I}

def weight (C : Finset (Finset I)) := ∑ s ∈ C, (s.card-1)

def Coarser (C H : Finset (Finset I)) := ∀ s ∈ C, ∃ t ∈ H, s ⊆ t

def join (C : Finset (Finset I)) (s t : Finset I) :=
  insert (s ∪ t) ((C.erase s).erase t)

theorem join_mono (C : Finset (Finset I)) (s t : Finset I) : Coarser C (join C s t) := by
  intro u hu
  rcases eq_or_ne u s with rfl|hs
  · exact ⟨_,Finset.mem_insert_self _ _,Finset.subset_union_left⟩
  rcases eq_or_ne u t with rfl|ht
  · exact ⟨_,Finset.mem_insert_self _ _,Finset.subset_union_right⟩
  exact ⟨u,Finset.mem_insert_of_mem (Finset.mem_erase.mpr
    ⟨ht,Finset.mem_erase.mpr ⟨hs,hu⟩⟩),Finset.Subset.refl _⟩

theorem join_charge (hs : s ∈ C) (ht : t ∈ C) : weight (join C s t) ≤ weight C+1 := by
  rcases eq_or_ne s t with rfl|he
  · simp [join,hs]
  have ht' := Finset.mem_erase.mpr ⟨Ne.symm he,ht⟩
  have h₁ : s.card-1+weight (C.erase s)=weight C :=
    Finset.add_sum_erase _ (fun v => v.card-1) hs
  have h₂ : t.card-1+weight ((C.erase s).erase t)=weight (C.erase s) :=
    Finset.add_sum_erase _ (fun v => v.card-1) ht'
  have h₃ := Finset.card_union_le s t
  unfold join
  by_cases hm : (s ∪ t) ∈ (C.erase s).erase t
  · rw [Finset.insert_eq_of_mem hm]
    omega
  rw [show weight (insert (s∪t) ((C.erase s).erase t)) =
      (s∪t).card-1+weight ((C.erase s).erase t) from Finset.sum_insert hm]
  omega

def connected (P : Bank ℝ I) (C : Finset (Finset I)) :=
  ∀ f ∈ P, ∃ s ∈ C, uses f s

def localRule (U : Set (I → ℝ)) (C : Finset (Finset I)) :=
  ∀ y, (∀ s ∈ C, ∃ x ∈ U, ∀ i ∈ s, x i=y i) → y ∈ U

theorem connected.more (h : connected P C) (he : Coarser C H) : connected P H := by
  intro f hf
  obtain ⟨s,hs,hu⟩ := h f hf
  obtain ⟨t,ht,he⟩ := he s hs
  exact ⟨t,ht,hu.more he⟩

theorem localRule.more (h : localRule U C) (he : Coarser C H) : localRule U H := by
  intro y hy
  apply h
  intro s hs
  obtain ⟨t,ht,he⟩ := he s hs
  obtain ⟨x,hx,h⟩ := hy t ht
  exact ⟨x,hx,fun i hi => h _ (he hi)⟩

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
