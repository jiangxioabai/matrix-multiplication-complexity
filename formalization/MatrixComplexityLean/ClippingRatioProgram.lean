import MatrixComplexityLean.ClippingReverseGradient

/-!
# Compiling the derivative ratios of the marked batch

Each output needs one multiplication and one division after the shared
reverse pass. The auxiliary coordinate is read directly from the input.
-/

namespace MatrixComplexity.PerExampleGradientClipping

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler

noncomputable section

variable {X R : Type*}

private def appendRatio (c : Code X R) (u : X) (dz du : R) : Code X (Option R) :=
  let withInput := c.append (.input u)
  let scaled := withInput.mulWire none (some dz)
  let quotient := scaled.divWire none (some (some du))
  quotient.view (fun
    | none => none
    | some r => some (some (some r)))

@[simp] private theorem appendRatio_value_old (c : Code X R) (u : X) (dz du : R)
    (input : X → ℝ) (r : R) :
    (appendRatio c u dz du).value input (some r) = c.value input r := by
  simp [appendRatio]

@[simp] private theorem appendRatio_value_new (c : Code X R) (u : X) (dz du : R)
    (input : X → ℝ) :
    (appendRatio c u dz du).value input none = input u * c.value input dz / c.value input du := by
  simp [appendRatio, Code.value_append_new, Gate.runWith]

@[simp] private theorem appendRatio_cost (c : Code X R) (u : X) (dz du : R) :
    (appendRatio c u dz du).arithmeticCount = c.arithmeticCount + 2 := by
  simp [appendRatio, Code.mulWire, Code.divWire, Gate.arithmeticCost, Nat.add_assoc]

private theorem appendRatio_regular (c : Code X R) (u : X) (dz du : R) (input : X → ℝ)
    (h : c.RegularAt input) (hdu : c.value input du ≠ 0) :
    (appendRatio c u dz du).RegularAt input := by
  simp only [appendRatio, Code.regularAt_view, Code.regularAt_divWire, Code.regularAt_mulWire,
    Code.value_mulWire_old, Code.value_append_old]
  exact ⟨⟨h,trivial⟩,hdu⟩

def ratioFamily (c : Code X R) : (n : ℕ) → (Fin n → X × R × R) → Code X (Fin n ⊕ R)
  | 0, _ => c.view (Sum.elim Fin.elim0 id)
  | n + 1, coords =>
    let prev := ratioFamily c n (fun i => coords i.succ)
    let cur := appendRatio prev (coords 0).1 (.inr (coords 0).2.1) (.inr (coords 0).2.2)
    cur.view (Sum.elim (Fin.cases none (fun i => some (.inl i))) (fun r => some (.inr r)))

/-- The family shares the entire reverse program. Its cost is exactly two
additional arithmetic gates per recovered output. -/
theorem ratioFamily_spec (c : Code X R) (n : ℕ) (coords : Fin n → X × R × R) :
    let f := ratioFamily c n coords
    (∀ input r, f.value input (.inr r) = c.value input r) ∧
    (∀ input i, f.value input (.inl i) =
      input (coords i).1 * c.value input (coords i).2.1 / c.value input (coords i).2.2) ∧
    f.arithmeticCount = c.arithmeticCount + 2 * n ∧
    ∀ input, c.RegularAt input → (∀ i, c.value input (coords i).2.2 ≠ 0) → f.RegularAt input := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => rfl, fun _ i => Fin.elim0 i, ?_, fun _ hc _ => hc⟩
    simp [ratioFamily]
  | succ n ih =>
    obtain ⟨hold, hratio, hcost, hreg⟩ := ih (fun i => coords i.succ)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro input r
      simpa [ratioFamily] using hold input r
    · intro input i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [ratioFamily, hold]
      · simpa [ratioFamily] using hratio input j
    · rw [ratioFamily, Code.arithmeticCount_view, appendRatio_cost, hcost, Nat.mul_succ, Nat.add_assoc]
    · intro input hc hdu
      rw [ratioFamily, Code.regularAt_view]
      apply appendRatio_regular
      · exact hreg input hc (fun i => hdu i.succ)
      · rw [hold]
        exact hdu 0

theorem deriv_half_square {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) :
    deriv (fun t => f t ^ 2 / 2) 0 = f 0 * d := by
  convert ((hf.pow 2).div_const 2).deriv using 1 <;> ring

/-- The common batch scalar introduced by differentiating its half-square
cancels in the quotient. -/
theorem half_square_ratio_eq {fz fu : ℝ → ℝ} {dz du u : ℝ}
    (hz : HasDerivAt fz dz 0) (hu : HasDerivAt fu du 0)
    (hbase : fz 0 = fu 0) (hne : fu 0 ≠ 0) (hdu : du ≠ 0) :
    (u * deriv (fun t => fz t ^ 2 / 2) 0) / deriv (fun t => fu t ^ 2 / 2) 0 = u * dz / du := by
  rw [deriv_half_square hz, deriv_half_square hu, hbase]
  field_simp [hne, hdu]
  <;> ring

end

end MatrixComplexity.PerExampleGradientClipping
