import MatrixComplexityLean.LogFormsReduce

/-! # Independence of logarithmic differentials -/

noncomputable section
namespace MatrixComplexity.Functional.LogForms

open Finset
variable {V R K I : Type} [AddCommGroup V] [Module ℚ V] [Field R] [Field K]
    [Algebra R K] [CharZero K] {s : Finset I} {j : I} {f : I → V} {c : I → K}

namespace Family
open scoped Classical

/-- In a minimal relation, divide by a nonzero coefficient and
differentiate it. The resulting shorter relation makes all normalized
coefficients constants. A residue at the corresponding parameter gives
another reduction by an integral change of the original family. -/
theorem independent [IsAlgClosed K] (A : Family R K V) (hf : Free s f)
    (h : A.Relation f s c) : ∀ j ∈ s, c j = 0 := by
  induction s using Finset.strongInductionOn generalizing c f with
  | _ s ih =>
    intro j hj
    by_contra hn
    obtain ⟨b,hb,hj'⟩ := A.normalize h hn
    have hs := erase_ssubset hj
    obtain ⟨M,hM,hreg⟩ := A.move _ (hf.nonzero hj)
    have hc (i) (hi : i ∈ s) : M (b i) = 0 := by
      by_cases e : i = j
      · rw [e,hj',Derivation.map_one_eq_zero]
      have hu := A.differentiated hb M hreg
      have hv := A.erase hu hj (by intro D; simp [hj'])
      exact ih (s.erase j) hs (hf.drop hj) hv i (mem_erase.mpr ⟨e,hi⟩)
    have he (D : Derivation R K K) :
        ∑ i ∈ s, b i * (D (A.y (f i)) / A.y (f i) - D (A.x (f i))) = 0 := by
      simpa only [A.eval] using hb D
    obtain ⟨m,hm,hb'⟩ := integral_relation M b (A.y ∘ f) (A.x ∘ f) hj hM hc
      (fun i _ => A.nonzero (f i)) he
    have hz := ih (s.erase j) hs (hf.alter hj m hm) (A.reduced hb hj m hb')
    rw [← Finset.sum_erase_add _ _ hj,Finset.sum_eq_zero
      (fun i hi => by rw [hz i hi,zero_mul]),zero_add,hj',one_mul] at hb'
    exact hm (Int.cast_eq_zero.mp hb')

end Family

end MatrixComplexity.Functional.LogForms
