import MatrixComplexityLean.LogFormsResidue

/-! # Extracting an integer relation by taking the value at zero -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Polynomial Differential

variable {E F : Type} [Field E] [Field F] [Algebra E F] {t x y : F} {a b : E}
variable [Differential F]

theorem Euler.dependent [CharZero E] {I : Type} {s : Finset I} {j : I} {r : ℕ}
    (h : Euler E t) (c : I → E) (y : I → F) (g : F)
    (he : ∑ i ∈ s, algebraMap E F (c i) * logDeriv (y i) = g′)
    (hj : y j = t^r) (hr : 0 < r) :
    ∃ m : I → ℤ, m j ≠ 0 ∧ ∑ i ∈ s, c i * (m i:E) = 0 := by
  have ha (i) : ∃ k : ℤ, Value t (logDeriv (y i)) (k:E) := by
    by_cases h0 : y i = 0
    · exact ⟨0,by simpa [h0] using Value.zero (E:=E) t⟩
    exact h.res h0
  choose m hm using ha
  refine ⟨m,?_,h.exact_zero (x:=g) ?_⟩
  · have hu : Value t (logDeriv (y j)) (r:E) := by
      rw [hj,logDeriv_pow,h.at_gen]
      simpa using Value.const t (r:E)
    have eq := (hm j).unique hu h.trans
    intro e
    rw [e,Int.cast_zero] at eq
    exact (Nat.cast_ne_zero.mpr hr.ne') eq.symm
  · rw [← he]
    exact Value.sum fun i _ => (Value.const t (c i)).mul (hm i)

end MatrixComplexity.Functional.LogForms
