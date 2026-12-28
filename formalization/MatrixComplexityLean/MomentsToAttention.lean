import MatrixComplexityLean.PolynomialMoments
import MatrixComplexityLean.PolynomialAttentionInterpolation

/-! # Computing exact attention from the distinct moment coordinates -/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention.Multipoint

open CircuitWork PolynomialKernelFeatures Set
open scoped Classical

variable {N d r : ℕ}

/-- Group all ordered tensor slots giving the same monomial. -/
def weight (m : Mon d r) :=
  ∑ p : Slot d r, if mon p = m then reciprocalFactorial p.1.val else 0

theorem expansion (r : ℕ) (x y : Data (Fin d)) :
    expTaylor r (PolynomialKernelFeatures.dotProduct x y) =
      ∑ m : Mon d r, m.val x * (weight m * m.val y) := by
  have he : expTaylor r (PolynomialKernelFeatures.dotProduct x y) =
      ∑ p : Slot d r, reciprocalFactorial p.1.val * ((mon p).val x * (mon p).val y) := by
    rw [expTaylor_eq_polyFunction,polyFunction,← Fin.sum_univ_eq_sum_range]
    unfold Slot
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [polynomial_kernel_feature_identity,Finset.mul_sum]
    rfl
  rw [he]
  simp only [weight,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Mon d r))]
  apply Finset.sum_congr rfl
  intro p _
  simp only [ite_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  ring

def keyValues (z : Data (Inputs N d)) : Data (Rows N d ⊕ Fin N) :=
  Sum.elim (fun p => z (.inl (.inr p))) (fun j => z (.inr j))

def coefficientInput (r : ℕ) (z : Data (Inputs N d)) : Data (Rows N d ⊕ Mon d r) :=
  Sum.elim (fun p => z (.inl (.inl p)))
    (fun m => weight m * moments N d r (keyValues z) m)

theorem numerator_eq (z : Data (Inputs N d)) (i : Fin N) :
    numerator N d r z i = evaluate N d r (coefficientInput r z) i := by
  have he (j : Fin N) : expTaylor r (score z i j) =
      ∑ m : Mon d r, m.val (fun a => z (qPort i a)) *
        (weight m * m.val (fun a => z (kPort j a))) :=
    expansion r _ _
  simp only [numerator,readout,he,evaluate,applyMatrix,entry,coefficientInput,moments,
    keyValues,Function.comp_apply,Sum.elim_inl,Sum.elim_inr,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro j _
  simp only [qPort,kPort,vPort,mul_assoc]

theorem attention_of_moments (hN : 2 ≤ N) (hd : 1 ≤ d) (hr : Even r) (hr' : 1 ≤ r) :
    C N d r ≤ (6 + 2*transposeFactor r)*T N d r := by
  letI : NeZero N := ⟨by omega⟩
  have ht := T_attained N d r
  have hcard := distinct_moments hN ht
  have hn := moment_inputs hN hr' ht
  have he := (transpositions hN hd hr').1
  have hkey : DF (keyValues (N := N) (d := d)) 0 := by
    apply (read true univ (Sum.elim (fun p => Sum.inl (Sum.inr p)) Sum.inr)).congr
    intro z p; cases p <;> rfl
  have h := ((hkey.thenDo ht).thenDo (df_scale weight id)).keepInputs
  have h' := h.view (Sum.elim (fun p => Sum.inl (Sum.inl (Sum.inl p))) Sum.inr)
  have h'' : DF (coefficientInput (N := N) (d := d) r) (T N d r+Fintype.card (Mon d r)) := by
    rw [zero_add] at h'
    apply h'.congr
    intro z p; cases p <;> rfl
  have hnum := (h''.thenDo (E_attained N d r)).congr
    (f' := numerator N d r) (fun z i => (numerator_eq z i).symm)
  exact (minimumEAC_le (global_of_numerator hr hnum)).trans (by nlinarith)

end MatrixComplexity.ExactPolynomialAttention.Multipoint
