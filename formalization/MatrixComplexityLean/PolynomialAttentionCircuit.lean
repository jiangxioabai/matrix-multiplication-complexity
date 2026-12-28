import MatrixComplexityLean.CircuitQuotient
import MatrixComplexityLean.ArithmeticInputCode
import MatrixComplexityLean.PolynomialAttentionNormalization

/-!
# Circuit normalization for polynomial attention

Run the numerator program on the original values and on all-one values.
The latter yields the denominator with the same query and key wires. One
division per output completes the globally regular attention program.
-/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention

open ArithmeticInputCode
open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler

variable {Q J X R : Type*}

private def unitValues (input : (Q ⊕ J) → ℝ) : (Q ⊕ J) → ℝ :=
  Sum.elim (input ∘ Sum.inl) (fun _ => 1)

private def unitValuePorts (l : ℕ) : (Q ⊕ J) → Fin l ⊕ Option (Q ⊕ J) :=
  Sum.elim (fun q => .inr (some (.inl q))) (fun _ => .inr none)

/-- The two runs share the input wires and the constant one. -/
private def pairedNumerator [Fintype Q] [Fintype J] {n : ℕ}
    (c : Code (Q ⊕ J) (Fin n)) : Code (Q ⊕ J) (Fin n ⊕ Fin n) :=
  let inputs := (inputCode (Q ⊕ J)).constantWire 1
  let numerators := inputs.inlineProgram (c.program.renameInputs some)
  let both := numerators.inlineProgram (c.program.renameInputs (unitValuePorts c.length))
  both.view (Sum.elim (fun i => .inr (.inl (c.port i))) (fun i => .inl (c.port i)))

private theorem pairedNumerator_first [Fintype Q] [Fintype J] {n : ℕ}
    (c : Code (Q ⊕ J) (Fin n)) (input : (Q ⊕ J) → ℝ) (i : Fin n) :
    (pairedNumerator c).value input (.inl i) = c.value input i := by
  simp only [pairedNumerator, Code.value_view, Sum.elim_inl, Code.inlineProgram_value_outer,
    Code.inlineProgram_value_register, Program.eval_renameInputs, Function.comp_def,
    Code.value_constantWire_old, inputCode_value] <;> rfl

private theorem pairedNumerator_second [Fintype Q] [Fintype J] {n : ℕ}
    (c : Code (Q ⊕ J) (Fin n)) (input : (Q ⊕ J) → ℝ) (i : Fin n) :
    (pairedNumerator c).value input (.inr i) = c.value (unitValues input) i := by
  simp only [pairedNumerator, Code.value_view, Sum.elim_inr, Code.inlineProgram_value_register,
    Program.eval_renameInputs, Function.comp_def]
  rw [show (fun z =>
      (((inputCode (Q ⊕ J)).constantWire 1).inlineProgram (c.program.renameInputs some)).value
        input (unitValuePorts c.length z)) = unitValues input from by
    funext z
    cases z <;> simp [unitValuePorts, unitValues]] <;> rfl

private theorem pairedNumerator_cost [Fintype Q] [Fintype J] {n : ℕ}
    (c : Code (Q ⊕ J) (Fin n)) :
    (pairedNumerator c).arithmeticCount = c.arithmeticCount + c.arithmeticCount := by
  change _ = c.program.arithmeticCount + c.program.arithmeticCount
  simp [pairedNumerator, Code.inlineProgram_arithmeticCount, Code.constantWire, Gate.arithmeticCost]

private theorem pairedNumerator_regular [Fintype Q] [Fintype J] {n : ℕ}
    (c : Code (Q ⊕ J) (Fin n)) (hc : c.DivisionFree) (input : (Q ⊕ J) → ℝ) :
    (pairedNumerator c).RegularAt input := by
  simp only [pairedNumerator, Code.regularAt_view, Code.inlineProgram_regularAt,
    Code.regularAt_constantWire]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (inputCode (Q ⊕ J)).program.standardRegularAt_of_divisionFree inputCode_divisionFree input
  all_goals
    apply Program.standardRegularAt_of_divisionFree
    simpa only [Program.divisionFree_renameInputs] using! hc

open CircuitWork

/-- Compile the normalized evaluation with exactly one division per row after
the two copies of the numerator computation. -/
def compileNormalizedAttention [Fintype Q] [Fintype J] {n : ℕ}
    (c : Code (Q ⊕ J) (Fin n)) : Code (Q ⊕ J) (Fin n) :=
  (appendQuotients (pairedNumerator c) n (fun i => (.inl i, .inr i))).view Sum.inl

/-- The upper reduction in Theorem 3.4 holds on all real inputs for even
truncation degree and a nonempty key set. -/
theorem compileNormalizedAttention_spec [Fintype Q] [Fintype J] [Nonempty J] {r n : ℕ}
    (hr : Even r) (c : Code (Q ⊕ J) (Fin n)) (hfree : c.DivisionFree)
    (scores : (Q → ℝ) → Fin n → J → ℝ)
    (hnum : ∀ input i, c.value input i =
      ∑ j, expTaylor r (scores (input ∘ Sum.inl) i j) * input (.inr j)) :
    let f := compileNormalizedAttention c
    f.arithmeticCount = 2 * c.arithmeticCount + n ∧
    (∀ input, f.RegularAt input) ∧
    ∀ input i, f.value input i =
      (∑ j, expTaylor r (scores (input ∘ Sum.inl) i j) * input (.inr j)) /
        (∑ j, expTaylor r (scores (input ∘ Sum.inl) i j)) := by
  have hden (input : (Q ⊕ J) → ℝ) (i : Fin n) :
      (pairedNumerator c).value input (.inr i) = ∑ j, expTaylor r (scores (input ∘ Sum.inl) i j) := by
    rw [pairedNumerator_second, hnum]
    simp [unitValues, Function.comp_def]
  obtain ⟨_, hvalue, hcost, hreg⟩ := appendQuotients_spec (pairedNumerator c) n
    (fun i => (.inl i, .inr i))
  refine ⟨?_, ?_, ?_⟩
  · rw [compileNormalizedAttention, Code.arithmeticCount_view, hcost, pairedNumerator_cost, two_mul]
  · intro input
    rw [compileNormalizedAttention, Code.regularAt_view]
    apply hreg input (pairedNumerator_regular c hfree input)
    intro i
    rw [hden]
    exact (expTaylor_denominator_pos hr (scores (input ∘ Sum.inl) i)).ne'
  · intro input i
    rw [compileNormalizedAttention, Code.value_view, hvalue, pairedNumerator_first, hden, hnum]

end MatrixComplexity.ExactPolynomialAttention
