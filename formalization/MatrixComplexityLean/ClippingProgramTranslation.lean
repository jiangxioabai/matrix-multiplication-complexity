import MatrixComplexityLean.ClippingSquareRootGates
import MatrixComplexityLean.VerificationReverseCompiler
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Translating positive square-root paths for reverse differentiation

The translation is used in the lower bound. On a frozen regular path,
each square root is exactly an exponential of half a logarithm. This
allows the existing reverse compiler to differentiate the translated path.
-/

namespace MatrixComplexity.PerExampleGradientClipping

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler

noncomputable section

variable {X : Type*} {n : ℕ}

private def appendRoot (c : Code X (Fin n)) (a : Fin n) : Code X (Option (Fin n)) :=
  let logarithm := c.append (.unary Unary.log (c.port a))
  let withHalf := logarithm.constantWire (1 / 2)
  let scaled := withHalf.mulWire none (some none)
  let exp := scaled.append (.unary Unary.exp (scaled.port none))
  exp.view (fun
    | none => none
    | some j => some (some (some (some j))))

private theorem appendRoot_value_new (c : Code X (Fin n)) (input : X → ℝ) (a : Fin n)
    (ha : 0 < c.value input a) : (appendRoot c a).value input none = Real.sqrt (c.value input a) := by
  unfold appendRoot
  simp only [Code.value_view, Code.value_append_new, Gate.runWith, Unary.exp]
  change Real.exp ((((c.append (.unary Unary.log (c.port a))).constantWire (1 / 2)).mulWire none
    (some none)).value input none) = _
  simp only [Code.value_mulWire_new, Code.value_constantWire_new, Code.value_constantWire_old,
    Code.value_append_new, Gate.runWith, Unary.log]
  change Real.exp (1 / 2 * Real.log (c.value input a)) = _
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha, mul_comm]

private theorem appendRoot_regular (c : Code X (Fin n)) (input : X → ℝ) (a : Fin n)
    (hc : c.RegularAt input) (ha : 0 < c.value input a) : (appendRoot c a).RegularAt input := by
  unfold appendRoot
  rw [Code.regularAt_view]
  refine ⟨?_, Or.inl rfl⟩
  change (((c.append (.unary Unary.log (c.port a))).constantWire (1 / 2)).mulWire none
    (some none)).RegularAt input
  rw [Code.regularAt_mulWire, Code.regularAt_constantWire]
  exact ⟨hc, Or.inr ⟨rfl, ha⟩⟩

private def translateStep (c : Code X (Fin n)) (g : Gate X n) : Code X (Option (Fin n)) :=
  match g with
  | .input x => c.append (.input x)
  | .constant x => c.constantWire x
  | .add i j => c.addWire i j
  | .sub i j => c.subWire i j
  | .binary op i j => c.append (.binary op (c.port i) (c.port j))
  | .unary _ i => appendRoot c i

private def liftedPort : Fin (n + 1) → Option (Fin n) := Fin.cases none some

def translateSquareRoots : {r : ℕ} → Program X r → Code X (Fin r)
  | 0, .empty => Code.ofProgram .empty
  | _ + 1, .push prev g => (translateStep (translateSquareRoots prev) g).view liftedPort

theorem translateSquareRoots_cost (P : Program X n) :
    (translateSquareRoots P).arithmeticCount ≤ 3 * P.arithmeticCount := by
  induction P with
  | empty => rfl
  | push prev g ih =>
    cases g <;>
      simp only [translateSquareRoots, translateStep, appendRoot, Code.arithmeticCount_view,
        Code.constantWire, Code.addWire, Code.subWire, Code.mulWire, Code.arithmeticCount_append,
        Program.arithmeticCount, Gate.arithmeticCost] <;> omega

/-- Every register is preserved on the original regular domain, and the
translated code satisfies the standard extended arithmetic gate domains. -/
theorem translateSquareRoots_spec (P : Program X n) (input : X → ℝ) (h : clipRegularAt input P) :
    (translateSquareRoots P).RegularAt input ∧
      ∀ i, (translateSquareRoots P).value input i = P.eval input i := by
  induction P with
  | empty => exact ⟨trivial, fun i => Fin.elim0 i⟩
  | @push r prev g ih =>
    let c := translateSquareRoots prev
    obtain ⟨hreg, heval⟩ := ih h.1
    have hc : c.RegularAt input := hreg
    have hval (i : Fin r) : c.value input i = prev.eval input i := heval i
    have hnew : (translateStep c g).RegularAt input ∧
        (translateStep c g).value input none =
          g.runWith id input (· + ·) (· - ·) Unary.value Binary.value (prev.eval input) := by
      cases g with
      | input x => exact ⟨⟨hc, trivial⟩, by simp [translateStep, Code.value_append_new, Gate.runWith]⟩
      | constant x => exact ⟨by simpa [translateStep] using hc, by simp [translateStep, Gate.runWith]⟩
      | add i j => exact ⟨by simpa [translateStep] using hc, by simp [translateStep, Gate.runWith, hval]⟩
      | sub i j => exact ⟨by simpa [translateStep] using hc, by simp [translateStep, Gate.runWith, hval]⟩
      | binary op i j =>
        have hd : op = Binary.mul ∨ (op = Binary.div ∧ c.value input j ≠ 0) := by
          rw [hval]
          exact h.2
        refine ⟨⟨hc, hd⟩, ?_⟩
        rw [translateStep, Code.value_append_new]
        change op.value (c.value input i) (c.value input j) = _
        simp only [Gate.runWith, hval]
      | unary op a =>
        have hs : op = squareRoot ∧ 0 < prev.eval input a := h.2
        obtain ⟨rfl, ha⟩ := hs
        have ha' : 0 < c.value input a := (hval a).symm ▸ ha
        refine ⟨appendRoot_regular c input a hc ha', ?_⟩
        change (appendRoot c a).value input none = Real.sqrt (prev.eval input a)
        rw [appendRoot_value_new c input a ha', hval]
    refine ⟨hnew.1, ?_⟩
    intro i
    refine Fin.cases hnew.2 (fun j => ?_) i
    change (translateStep c g).value input (some j) = prev.eval input j
    cases g <;> simp [translateStep, appendRoot, hval]

end

end MatrixComplexity.PerExampleGradientClipping
