import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Basic.Real.Basic

/-!
# Common monomial weights for translated orthants

The finite collection of numerator and denominator supports admits positive
integer weights separating all its monomials. Using the same weights for
all supports lets one positive-power slack curve work for the whole tree.
-/

namespace MatrixComplexity.BatchedTop1

open Set
open scoped BigOperators

private theorem ofDigits_ofFn_weight (base : ℕ) {n : ℕ} (β : Fin n → ℕ) :
    Nat.ofDigits base (List.ofFn β) = ∑ i : Fin n, β i * base ^ i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ, ih,
      Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.val_succ, pow_succ]
    ac_rfl

/-- Positive integer coordinate weights separate any finite set of exponent
vectors. The proof uses the exponent vectors as digits in a common base. -/
theorem exists_separating_slackWeights {L : Type*} [Fintype L] (S : Finset (L →₀ ℕ)) :
    ∃ weight : L → ℕ, (∀ j, 0 < weight j) ∧
      Set.InjOn (fun β : L →₀ ℕ => ∑ j, β j * weight j) (↑S : Set (L →₀ ℕ)) := by
  classical
  let index := Fintype.equivFin L
  let maxDigit := S.sup fun β => Finset.univ.sup fun j => β j
  let base := maxDigit + 2
  have hbase : 1 < base := by dsimp [base]; omega
  let weight (j : L) := base ^ (index j).val
  have hbound (β : L →₀ ℕ) (hβ : β ∈ S) (j : L) : β j < base := by
    have hj : β j ≤ Finset.univ.sup (fun k => β k) := Finset.le_sup (Finset.mem_univ j)
    have hβmax : Finset.univ.sup (fun k => β k) ≤ maxDigit :=
      Finset.le_sup (f := fun γ : L →₀ ℕ => Finset.univ.sup fun k => γ k) hβ
    have h := hj.trans hβmax
    dsimp [base]
    omega
  have hsum (β : L →₀ ℕ) : (∑ j, β j * weight j) = Nat.ofDigits base (List.ofFn (β ∘ index.symm)) := by
    rw [ofDigits_ofFn_weight]
    refine Fintype.sum_equiv index _ _ (fun j => ?_)
    simp only [Function.comp_apply, Equiv.symm_apply_apply, weight]
  refine ⟨weight, fun j => pow_pos (lt_trans zero_lt_one hbase) _, ?_⟩
  intro β hβ γ hγ heq
  have hDigits : Nat.ofDigits base (List.ofFn (β ∘ index.symm)) =
      Nat.ofDigits base (List.ofFn (γ ∘ index.symm)) := (hsum β).symm.trans (heq.trans (hsum γ))
  have hβdigits : ∀ a ∈ List.ofFn (β ∘ index.symm), a < base :=
    List.forall_mem_ofFn_iff.mpr (fun j => hbound β hβ (index.symm j))
  have hγdigits : ∀ a ∈ List.ofFn (γ ∘ index.symm), a < base :=
    List.forall_mem_ofFn_iff.mpr (fun j => hbound γ hγ (index.symm j))
  have heqFn : β ∘ index.symm = γ ∘ index.symm := List.ofFn_injective
    (Nat.ofDigits_inj_of_len_eq hbase (by simp) hβdigits hγdigits hDigits)
  ext j
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun heqFn (index j)

/-- One choice of positive weights separates the monomials in every
polynomial of a finite family. This includes all test and divisor fractions
after taking both their numerators and their denominators. -/
theorem exists_slackWeights_for_polynomial_supports {C L : Type*} [Fintype C] [Fintype L]
    (p : C → MvPolynomial L ℝ) :
    ∃ weight : L → ℕ, (∀ j, 0 < weight j) ∧
      ∀ c, Set.InjOn (fun β : L →₀ ℕ => ∑ j, β j * weight j) (↑(p c).support : Set (L →₀ ℕ)) := by
  classical
  let support := Finset.univ.biUnion fun c => (p c).support
  obtain ⟨weight, hpos, hsep⟩ := exists_separating_slackWeights support
  refine ⟨weight, hpos, fun c => hsep.mono ?_⟩
  intro β hβ
  exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hβ⟩

end MatrixComplexity.BatchedTop1
