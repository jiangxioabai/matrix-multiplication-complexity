import MatrixComplexityLean.CircuitWork

/-! # Simultaneous regular quotients on named ports -/

noncomputable section

namespace MatrixComplexity.CircuitWork

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
open ArithmeticInputCode Set

variable {X R : Type*}

def appendQuotients (c : Code X R) : (n : ℕ) → (Fin n → R × R) → Code X (Fin n ⊕ R)
  | 0, _ => c.view (Sum.elim Fin.elim0 id)
  | n + 1, pairs =>
    let prev := appendQuotients c n (fun i => pairs i.succ)
    let current := prev.divWire (.inr (pairs 0).1) (.inr (pairs 0).2)
    current.view (Sum.elim (Fin.cases none (fun i => some (.inl i))) (fun r => some (.inr r)))

theorem appendQuotients_spec (c : Code X R) (n : ℕ) (pairs : Fin n → R × R) :
    let f := appendQuotients c n pairs
    (∀ input r, f.value input (.inr r) = c.value input r) ∧
    (∀ input i, f.value input (.inl i) = c.value input (pairs i).1 / c.value input (pairs i).2) ∧
    f.arithmeticCount = c.arithmeticCount + n ∧
    (∀ input, c.RegularAt input → (∀ i, c.value input (pairs i).2 ≠ 0) → f.RegularAt input) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => rfl, fun _ i => Fin.elim0 i, ?_, fun _ hc _ => hc⟩
    simp [appendQuotients]
  | succ n ih =>
    obtain ⟨hold, hquotient, hcost, hreg⟩ := ih (fun i => pairs i.succ)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro input r
      simpa [appendQuotients] using hold input r
    · intro input i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [appendQuotients, hold]
      · simpa [appendQuotients] using hquotient input j
    · simp [appendQuotients, Code.divWire, Gate.arithmeticCost, hcost, Nat.add_assoc]
    · intro input hc hden
      simp only [appendQuotients, Code.regularAt_view, Code.regularAt_divWire]
      refine ⟨hreg input hc (fun i => hden i.succ), ?_⟩
      rw [hold]
      exact hden 0

theorem Computes.quotients {J : Type*} [Fintype J] {U : Set (Data X)} {f : Data X → Data R} {s : ℕ}
    (hf : EAC U f s) (a b : J → R) (hn : ∀ x ∈ U, ∀ j, f x (b j) ≠ 0) :
    EAC U (fun x j => f x (a j) / f x (b j)) (s + Fintype.card J) := by
  let e := Fintype.equivFin J
  obtain ⟨c, hc, _, hv⟩ := hf
  let pairs := fun i => (a (e.symm i), b (e.symm i))
  let q := appendQuotients c _ pairs
  obtain ⟨_, he, hw, hr⟩ := appendQuotients_spec c _ pairs
  refine ⟨q.view (Sum.inl ∘ e), ?_, by simp, ?_⟩
  · rw [Code.arithmeticCount_view, show q.arithmeticCount = _ from hw]
    exact Nat.add_le_add_right hc _
  intro x hx
  obtain ⟨hr', hv'⟩ := hv x hx
  constructor
  · apply hr x hr'
    intro i
    rw [hv']
    exact hn x hx _
  · funext j
    simp only [Code.value_view, Function.comp_apply, q, he, pairs, Equiv.symm_apply_apply, hv']

end MatrixComplexity.CircuitWork
