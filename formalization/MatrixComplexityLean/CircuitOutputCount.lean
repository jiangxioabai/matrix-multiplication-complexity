import MatrixComplexityLean.CircuitWork

/-! Distinct outputs which are neither inputs nor constants cost separate gates. -/

noncomputable section

namespace MatrixComplexity.CircuitWork

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler

variable {I J : Type*}

private theorem cover {n : ℕ} (P : Program I n) :
    ∃ S : Finset (Data I → ℝ), S.card ≤ P.arithmeticCount ∧ ∀ i : Fin n,
      (fun x => P.eval x i) ∈ S ∨ (∃ a, ∀ x, P.eval x i = a) ∨ (∃ j, ∀ x, P.eval x i = x j) := by
  classical
  induction P with
  | empty => exact ⟨∅,le_rfl,fun i => Fin.elim0 i⟩
  | @push n P g ih =>
    obtain ⟨S,hs,h⟩ := ih
    let f := fun x => (P.push g).eval x 0
    let T := if g.arithmeticCost = 0 then S else insert f S
    have sub : S ⊆ T := by unfold T; split <;> simp
    refine ⟨T,?_,?_⟩
    · rw [Program.arithmeticCount]
      unfold T
      split
      · exact hs.trans (Nat.le_add_right _ _)
      · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add hs (by omega))
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · by_cases hc : g.arithmeticCost = 0
        · right
          cases g <;> simp [Gate.arithmeticCost] at hc
          · rename_i a
            exact Or.inl ⟨a,fun x => rfl⟩
          · rename_i i
            exact Or.inr ⟨i,fun x => rfl⟩
        · left
          change f ∈ T
          simp [T,hc]
      · have e : ∀ x, (P.push g).eval x j.succ = P.eval x j := by
          intro x
          simp only [Program.eval,Program.runWith,Fin.cons_succ]
        simp only [e]
        exact (h j).imp_left (@sub _)

theorem distinct_outputs [Fintype J] {s : ℕ} {F : Data I → Data J}
    (hc : EAC Set.univ F s)
    (hi : Function.Injective (fun j => fun x => F x j))
    (hn : ∀ j i, ∃ x, F x j ≠ x i)
    (hv : ∀ j, ∃ x y, F x j ≠ F y j) :
    Fintype.card J ≤ s := by
  classical
  obtain ⟨c,hs,_,he⟩ := hc
  obtain ⟨S,hS,h⟩ := cover c.program
  have hx (j : J) (x : Data I) : c.program.eval x (c.port j) = F x j := congrFun (he _ trivial).2 _
  have hm (j : J) : (fun x => F x j) ∈ S := by
    have h' := h (c.port j)
    simp only [hx] at h'
    rcases h' with h'|⟨a,ha⟩|⟨i,hi'⟩
    · exact h'
    · obtain ⟨x,y,hxy⟩ := hv j
      exact False.elim (hxy ((ha x).trans (ha y).symm))
    · obtain ⟨x,hx'⟩ := hn j i
      exact False.elim (hx' (hi' x))
  have hcard := Fintype.card_le_of_injective (fun j => (⟨fun x => F x j,hm j⟩ : S))
    (fun _ _ h => hi (congrArg Subtype.val h))
  rw [Fintype.card_coe] at hcard
  exact hcard.trans (hS.trans hs)

end MatrixComplexity.CircuitWork
