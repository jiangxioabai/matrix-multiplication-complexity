import MatrixComplexityLean.TopRegister

/-! # Branch-free row winners with numerical labels -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open ArithmeticFormula
variable {r c : ℕ}

def strictRows (r c : ℕ) : Set (Data (Fin r × Fin c)) :=
  {x | ∀ i, Function.Injective fun j => x (i,j)}

theorem row_winner (i : Fin r) (L : Finset (Fin c)) (hne : L.Nonempty) :
    ∃ w : Data (Fin r × Fin c) → Fin c,
      (∀ x ∈ strictRows r c, w x ∈ L ∧ ∀ j ∈ L, x (i,j) ≤ x (i,w x)) ∧
      EAC (strictRows r c) (fun x (b : Bool) =>
        if b then x (i,w x) else ((w x).val+1 : ℕ)) (L.card*14) := by
  induction L using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert j L hj ih =>
    by_cases h : L.Nonempty
    · obtain ⟨w,hw,hc⟩ := ih h
      let next (x : Data (Fin r × Fin c)) := if x (i,w x) < x (i,j) then j else w x
      refine ⟨next,?_,?_⟩
      · intro x hx
        obtain ⟨ha,hb⟩ := hw x hx
        unfold next
        split <;> constructor
        · simp
        · intro a ha'
          rcases Finset.mem_insert.mp ha' with rfl|hh
          · exact le_rfl
          · exact (hb a hh).trans (by order)
        · exact Finset.mem_insert_of_mem ha
        · intro a ha'
          rcases Finset.mem_insert.mp ha' with rfl|hh
          · exact le_of_not_gt (by assumption)
          · exact hb a hh
      · have hn : ∀ x ∈ strictRows r c, x (i,j) ≠ x (i,w x) :=
          fun x hx he => hj ((show j = w x from hx i he).symm ▸ (hw x hx).1)
        rw [Finset.card_insert_of_notMem hj,Nat.succ_mul]
        apply (couple hc.keepInputs (.inl (i,j)) (.inr true) (.inr false) ((j.val+1:ℕ):ℝ)
          hn).congr
        intro x b
        simp only [Sum.elim_inl,Sum.elim_inr,next,↓reduceIte,Bool.false_eq_true]
        split <;> simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      refine ⟨fun _ => j,by simp,?_⟩
      let f (b : Bool) : Formula (Fin r × Fin c) :=
        if b then .read (i,j) else .scalar ((j.val+1:ℕ):ℝ)
      apply ((df_formula f).asEAC _).mono _ |>.congr
      · intro x b; cases b <;> rfl
      · simp [f,Fintype.sum_bool,Formula.operations]

theorem winner_read [NeZero c] (r : ℕ) :
    EAC (strictRows r c) (fun x i => ((best (fun j : Fin c => x (i,j))).val+1:ℕ))
      (r*(c*14)) := by
  suffices h : ∀ i : Fin r, Budget (strictRows r c)
      (fun x (_ : Unit) => ((best (fun j : Fin c => x (i,j))).val+1:ℕ)) (c*14) (c*14) by
    simpa using (Budget.family (fun x i => ((best (fun j : Fin c => x (i,j))).val+1:ℕ)) h).eac
  intro i
  obtain ⟨w,hw,hc⟩ := row_winner (c := c) i Finset.univ Finset.univ_nonempty
  simp only [Finset.card_univ,Fintype.card_fin] at hc
  obtain ⟨u,hu,_,he⟩ := hc
  have H : Budget (strictRows r c) (fun x (b : Bool) =>
        if b then x (i,w x) else ((w x).val+1 : ℕ)) (c*14) (c*14) :=
    ⟨u,hu,(transCount_arithmetic _).trans hu,he⟩
  apply (H.view (fun _ : Unit => false)).congrOn
  intro x hx _
  have e : best (fun j : Fin c => x (i,j)) = w x := (best_iff ..).mpr
    (fun a => ⟨(hw x hx).2 _ (Finset.mem_univ a),fun h => (hx i h).ge⟩)
  rw [e]; rfl

end MatrixComplexity.BatchedTop1
