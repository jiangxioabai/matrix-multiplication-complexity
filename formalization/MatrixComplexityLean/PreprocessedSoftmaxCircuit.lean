import MatrixComplexityLean.VerificationReverseCompiler
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Ring

/-!
# Arithmetic postprocessing for preprocessed softmax attention

The reference key has weight one after subtracting its score. Every other
key adds one exponential, one product, and two additions. Each row also
uses one division, with a positive denominator on every input.
-/

namespace MatrixComplexity.PreprocessedAttention

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler

noncomputable section

variable {X R : Type*}

private def expWire (c : Code X R) (read : R) : Code X (Option R) :=
  c.append (.unary Unary.exp (c.port read))

@[simp] private theorem expWire_value_new (c : Code X R) (read : R) (input : X → ℝ) :
    (expWire c read).value input none = Real.exp (c.value input read) := by
  rw [expWire, Code.value_append_new] <;> rfl

@[simp] private theorem expWire_value_old (c : Code X R) (read : R) (input : X → ℝ) (r : R) :
    (expWire c read).value input (some r) = c.value input r :=
  c.value_append_old (.unary Unary.exp (c.port read)) input r

@[simp] private theorem expWire_regular (c : Code X R) (read : R) (input : X → ℝ) :
    (expWire c read).RegularAt input ↔ c.RegularAt input := by
  simp [expWire, Code.RegularAt, Code.append, Program.StandardRegularAt]

private def accumulateWeight (c : Code X (Bool ⊕ R)) (read : R) (v : ℝ) : Code X (Bool ⊕ R) :=
  let weight := expWire c (.inr read)
  let withValue := weight.constantWire v
  let weighted := withValue.mulWire none (some none)
  let denom := weighted.addWire (some (some (some (.inl false)))) (some (some none))
  let numer := denom.addWire (some (some (some (some (.inl true))))) (some none)
  numer.view (Sum.elim (fun isNumerator : Bool => if isNumerator then none else some none)
    (fun r => some (some (some (some (some (.inr r)))))))

private theorem accumulateWeight_spec (c : Code X (Bool ⊕ R)) (read : R) (v : ℝ) :
    let f := accumulateWeight c read v
    (∀ input r, f.value input (.inr r) = c.value input (.inr r)) ∧
    (∀ input, f.value input (.inl false) = c.value input (.inl false) + Real.exp (c.value input (.inr read))) ∧
    (∀ input, f.value input (.inl true) = c.value input (.inl true) + v * Real.exp (c.value input (.inr read))) ∧
    f.arithmeticCount = c.arithmeticCount + 4 ∧
    ∀ input, c.RegularAt input → f.RegularAt input := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro input r
    simp [accumulateWeight]
  · intro input
    simp [accumulateWeight]
  · intro input
    simp [accumulateWeight]
  · simp [accumulateWeight, expWire, Code.constantWire, Code.addWire, Code.mulWire,
      Gate.arithmeticCost, Nat.add_assoc] <;> omega
  · intro input h
    simpa [accumulateWeight] using h

private theorem accumulateWeight_nonlinearCount (c : Code X (Bool ⊕ R)) (read : R) (v : ℝ) :
    (accumulateWeight c read v).nonlinearCount = c.nonlinearCount + 2 := by
  simp [accumulateWeight, expWire, Code.constantWire, Code.addWire, Code.mulWire,
    Gate.nonlinearCost, Nat.add_assoc] <;> omega

private def accumulateWeights (c : Code X (Bool ⊕ R)) : List (R × ℝ) → Code X (Bool ⊕ R)
  | [] => c
  | (r, v) :: rest => accumulateWeight (accumulateWeights c rest) r v

private theorem accumulateWeights_spec (c : Code X (Bool ⊕ R)) (terms : List (R × ℝ)) :
    let f := accumulateWeights c terms
    (∀ input r, f.value input (.inr r) = c.value input (.inr r)) ∧
    (∀ input, f.value input (.inl false) = c.value input (.inl false) +
      (terms.map fun p => Real.exp (c.value input (.inr p.1))).sum) ∧
    (∀ input, f.value input (.inl true) = c.value input (.inl true) +
      (terms.map fun p => p.2 * Real.exp (c.value input (.inr p.1))).sum) ∧
    f.arithmeticCount = c.arithmeticCount + 4 * terms.length ∧
    ∀ input, c.RegularAt input → f.RegularAt input := by
  induction terms with
  | nil => simp [accumulateWeights]
  | cons p rest ih =>
    obtain ⟨read, v⟩ := p
    obtain ⟨hOld, hDen, hNum, hCost, hReg⟩ := ih
    obtain ⟨hOld', hDen', hNum', hCost', hReg'⟩ := accumulateWeight_spec (accumulateWeights c rest) read v
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro input r
      exact (hOld' input r).trans (hOld input r)
    · intro input
      simp only [accumulateWeights, hDen', hDen, hOld, List.map_cons, List.sum_cons]
      ac_rfl
    · intro input
      simp only [accumulateWeights, hNum', hNum, hOld, List.map_cons, List.sum_cons]
      ac_rfl
    · rw [accumulateWeights, hCost', hCost, List.length_cons, Nat.mul_succ, Nat.add_assoc]
    · intro input h
      exact hReg' input (hReg input h)

private theorem accumulateWeights_nonlinearCount (c : Code X (Bool ⊕ R)) (terms : List (R × ℝ)) :
    (accumulateWeights c terms).nonlinearCount = c.nonlinearCount + 2 * terms.length := by
  induction terms with
  | nil => simp [accumulateWeights]
  | cons p terms ih =>
    cases p with
    | mk r v =>
      rw [accumulateWeights, accumulateWeight_nonlinearCount, ih, List.length_cons, Nat.mul_succ, Nat.add_assoc]

/-- Add an entire softmax row to a code representing the cached score differences. -/
def finishCachedRow (c : Code X R) (v₀ : ℝ) (terms : List (R × ℝ)) : Code X (Option R) :=
  let init := ((c.constantWire 1).constantWire v₀).view
    (Sum.elim (fun isNumerator : Bool => if isNumerator then none else some none)
      (fun r : R => some (some r)))
  let row := accumulateWeights init terms
  (row.divWire (.inl true) (.inl false)).view (fun
    | none => none
    | some r => some (.inr r))

def cachedRowReadout (value : R → ℝ) (v₀ : ℝ) (terms : List (R × ℝ)) : ℝ :=
  (v₀ + (terms.map fun p => p.2 * Real.exp (value p.1)).sum) /
    (1 + (terms.map fun p => Real.exp (value p.1)).sum)

theorem cachedRowReadout_denominator_pos (value : R → ℝ) (terms : List (R × ℝ)) :
    0 < 1 + (terms.map fun p => Real.exp (value p.1)).sum := by
  apply add_pos_of_pos_of_nonneg zero_lt_one
  exact List.sum_nonneg (fun _ h => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
    exact (Real.exp_pos _).le)

theorem finishCachedRow_spec (c : Code X R) (v₀ : ℝ) (terms : List (R × ℝ)) :
    let f := finishCachedRow c v₀ terms
    (∀ input r, f.value input (some r) = c.value input r) ∧
    (∀ input, f.value input none = cachedRowReadout (c.value input) v₀ terms) ∧
    f.arithmeticCount = c.arithmeticCount + (4 * terms.length + 1) ∧
    ∀ input, c.RegularAt input → f.RegularAt input := by
  let init := ((c.constantWire 1).constantWire v₀).view
    (Sum.elim (fun isNumerator : Bool => if isNumerator then none else some none)
      (fun r : R => some (some r)))
  let row := accumulateWeights init terms
  obtain ⟨hOld, hD, hN, hCost, hReg⟩ := accumulateWeights_spec init terms
  have hinit (input : X → ℝ) (r : R) : init.value input (.inr r) = c.value input r := by simp [init]
  have hden (input : X → ℝ) : row.value input (.inl false) =
      1 + (terms.map fun p => Real.exp (c.value input p.1)).sum := by
    change (accumulateWeights init terms).value input (.inl false) = _
    rw [hD]
    simp [init, hinit]
  have hnum (input : X → ℝ) : row.value input (.inl true) =
      v₀ + (terms.map fun p => p.2 * Real.exp (c.value input p.1)).sum := by
    change (accumulateWeights init terms).value input (.inl true) = _
    rw [hN]
    simp [init, hinit]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro input r
    change (row.divWire (.inl true) (.inl false)).value input (some (.inr r)) = _
    rw [Code.value_divWire_old]
    exact (hOld input r).trans (hinit input r)
  · intro input
    change (row.divWire (.inl true) (.inl false)).value input none = _
    rw [Code.value_divWire_new, hden, hnum, cachedRowReadout]
  · have hzero : init.arithmeticCount = c.arithmeticCount := by
      simp [init, Code.constantWire, Gate.arithmeticCost]
    change (row.divWire (.inl true) (.inl false)).arithmeticCount = _
    change (accumulateWeights init terms).arithmeticCount + 1 = _
    rw [hCost, hzero, Nat.add_assoc]
  · intro input hc
    change (row.divWire (.inl true) (.inl false)).RegularAt input
    rw [Code.regularAt_divWire, hden]
    exact ⟨hReg input (by simpa [init] using hc), (cachedRowReadout_denominator_pos (c.value input) terms).ne'⟩

/-- Each nonreference key contributes one exponential and one
multiplication. The final division is the remaining nonlinear gate. -/
theorem finishCachedRow_nonlinearCount (c : Code X R) (v₀ : ℝ) (terms : List (R × ℝ)) :
    (finishCachedRow c v₀ terms).nonlinearCount = c.nonlinearCount + (2 * terms.length + 1) := by
  simp [finishCachedRow, Code.divWire, Code.constantWire, Gate.nonlinearCost,
    accumulateWeights_nonlinearCount, Nat.add_assoc]

/-- Share the score program across every query row. -/
def finishCachedRows (c : Code X R) (v₀ : ℝ) :
    (k : ℕ) → (Fin k → List (R × ℝ)) → Code X (Fin k ⊕ R)
  | 0, _ => c.view (Sum.elim Fin.elim0 id)
  | k + 1, terms =>
    let tail := finishCachedRows c v₀ k (fun i => terms i.succ)
    let row := finishCachedRow tail v₀ ((terms 0).map fun p => (Sum.inr p.1, p.2))
    row.view (Sum.elim (Fin.cases none (fun i => some (.inl i))) (fun r => some (.inr r)))

theorem finishCachedRows_spec (c : Code X R) (v₀ : ℝ) (k m : ℕ)
    (terms : Fin k → List (R × ℝ)) (hlen : ∀ i, (terms i).length = m) :
    let f := finishCachedRows c v₀ k terms
    (∀ input r, f.value input (.inr r) = c.value input r) ∧
    (∀ input i, f.value input (.inl i) = cachedRowReadout (c.value input) v₀ (terms i)) ∧
    f.arithmeticCount = c.arithmeticCount + k * (4 * m + 1) ∧
    ∀ input, c.RegularAt input → f.RegularAt input := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => rfl, fun _ i => Fin.elim0 i, ?_, fun _ h => h⟩
    simp [finishCachedRows]
  | succ k ih =>
    let tail := finishCachedRows c v₀ k (fun i => terms i.succ)
    let first := (terms 0).map fun p => ((Sum.inr p.1 : Fin k ⊕ R), p.2)
    let row := finishCachedRow tail v₀ first
    obtain ⟨hkeep, hout, hcost, hreg⟩ := ih (fun i => terms i.succ) (fun i => hlen i.succ)
    obtain ⟨hkeep', hrow, hcost', hreg'⟩ := finishCachedRow_spec tail v₀ first
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro input r
      change row.value input (some (.inr r)) = _
      exact (hkeep' input (.inr r)).trans (hkeep input r)
    · intro input i
      refine Fin.cases ?_ (fun j => ?_) i
      · change row.value input none = _
        rw [hrow]
        have hh (r : R) : tail.value input (.inr r) = c.value input r := hkeep input r
        simp only [cachedRowReadout, first, List.map_map, Function.comp_def, hh]
      · change row.value input (some (.inl j)) = _
        exact (hkeep' input (.inl j)).trans (hout input j)
    · have ht : tail.arithmeticCount = c.arithmeticCount + k * (4 * m + 1) := hcost
      change row.arithmeticCount = _
      rw [hcost', ht, show first.length = m by simp [first, hlen]] <;> ring
    · intro input hc
      exact hreg' input (hreg input hc)

theorem finishCachedRows_nonlinearCount (c : Code X R) (v₀ : ℝ) (k m : ℕ)
    (terms : Fin k → List (R × ℝ)) (hlen : ∀ i, (terms i).length = m) :
    (finishCachedRows c v₀ k terms).nonlinearCount = c.nonlinearCount + k * (2 * m + 1) := by
  induction k with
  | zero => simp [finishCachedRows]
  | succ k ih =>
    simp only [finishCachedRows, Code.nonlinearCount_view, finishCachedRow_nonlinearCount, List.length_map, hlen]
    rw [ih (fun i => terms i.succ) (fun i => hlen i.succ)] <;> ring

end

end MatrixComplexity.PreprocessedAttention
