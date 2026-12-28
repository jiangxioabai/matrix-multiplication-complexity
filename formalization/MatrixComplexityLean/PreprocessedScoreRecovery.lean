import MatrixComplexityLean.PreprocessedExponentialIndependence
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Constant relations between fixed-value softmax residuals

On a query line the weights are positive multiples of exponentials.
Distinct pair frequencies force the coefficients of any constant linear
relation between the centered weighted values to be equal. This uses the
key condition only, and applies to every nonconstant value vector.
-/

namespace MatrixComplexity.PreprocessedAttention

open Set

variable {I : Type*} [Fintype I] [LinearOrder I]

def increasingKeyPairs (I : Type*) [Fintype I] [LinearOrder I] : Finset (I × I) :=
  Finset.univ.filter (fun p => p.1 < p.2)

private theorem sum_increasing_pairs_of_symmetric (g : I → I → ℝ)
    (hsymm : ∀ i j, g i j = g j i) (hdiag : ∀ i, g i i = 0) :
    (∑ i, ∑ j, g i j) = 2 * ∑ p ∈ increasingKeyPairs I, g p.1 p.2 := by
  let lo (i j : I) := if i < j then g i j else 0
  have hs (i j : I) : g i j = lo i j + lo j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [lo, hij, hij.not_gt]
    · simp [lo, hdiag]
    · simp [lo, hji, hji.not_gt, hsymm i j]
  have ht : (∑ i, ∑ j, lo i j) = ∑ p ∈ increasingKeyPairs I, g p.1 p.2 := by
    rw [← Fintype.sum_prod_type (fun p : I × I => lo p.1 p.2)]
    simp only [increasingKeyPairs, Finset.sum_filter, lo]
  have hsums : (∑ i, ∑ j, lo j i) = ∑ i, ∑ j, lo i j := by rw [Finset.sum_comm]
  calc
    _ = (∑ i, ∑ j, lo i j) + (∑ i, ∑ j, lo j i) := by
      simp only [hs, Finset.sum_add_distrib]
    _ = _ := by rw [hsums, ht, two_mul]

private theorem pair_difference_total (c v w : I → ℝ) :
    (∑ i, ∑ j, (c i - c j) * (v i - v j) * w i * w j) =
      2 * ((∑ i, c i * v i * w i) * (∑ j, w j) - (∑ i, c i * w i) * (∑ j, v j * w j)) := by
  calc
    _ = ∑ i, ∑ j, ((c i * v i * w i) * w j - (c i * w i) * (v j * w j) -
          (v i * w i) * (c j * w j) + w i * (c j * v j * w j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring

noncomputable def centeredWeight (v w : I → ℝ) (i : I) : ℝ :=
  (v i - (∑ j, v j * w j) / (∑ j, w j)) * w i

private theorem sum_pair_difference_zero (c v w : I → ℝ) (hden : (∑ i, w i) ≠ 0)
    (hvan : (∑ i, c i * centeredWeight v w i) = 0) :
    (∑ p ∈ increasingKeyPairs I, (c p.1 - c p.2) * (v p.1 - v p.2) * w p.1 * w p.2) = 0 := by
  let f := (∑ i, v i * w i) / (∑ i, w i)
  have hf : f * (∑ i, w i) = ∑ i, v i * w i := div_mul_cancel₀ _ hden
  have hsplit : (∑ i, c i * centeredWeight v w i) =
      (∑ i, c i * v i * w i) - f * (∑ i, c i * w i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold centeredWeight
    change c i * ((v i - f) * w i) = c i * v i * w i - f * (c i * w i)
    ring
  have hc : (∑ i, c i * v i * w i) = f * (∑ i, c i * w i) := sub_eq_zero.mp (hsplit.symm.trans hvan)
  have hproducts : (∑ i, c i * v i * w i) * (∑ i, w i) =
      (∑ i, c i * w i) * (∑ i, v i * w i) := by
    rw [hc, ← hf]
    ring
  let g (i j : I) := (c i - c j) * (v i - v j) * w i * w j
  have hsymm (i j : I) : g i j = g j i := by dsimp only [g]; ring
  have hdiag (i : I) : g i i = 0 := by simp [g]
  have hzero : (∑ i, ∑ j, g i j) = 0 := by
    simp only [g, pair_difference_total, hproducts, sub_self, mul_zero]
  rw [sum_increasing_pairs_of_symmetric g hsymm hdiag] at hzero
  change (2 : ℝ) * (∑ p ∈ increasingKeyPairs I, (c p.1 - c p.2) * (v p.1 - v p.2) * w p.1 * w p.2) = 0 at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)

/-- Every constant relation between the centered weighted values on a
nonempty query interval has constant coefficients. -/
theorem constant_relation_centered_exponentials (frequency amplitude values coeff : I → ℝ)
    {U : Set ℝ} (hopen : IsOpen U) (hne : U.Nonempty) (hamp : ∀ i, 0 < amplitude i)
    (hvalues : ∃ i j, values i ≠ values j)
    (hpairs : Set.InjOn (fun p : I × I => frequency p.1 + frequency p.2) (↑(increasingKeyPairs I) : Set (I × I)))
    (hvanish : ∀ t ∈ U,
      (∑ i, coeff i * centeredWeight values (fun j => amplitude j * Real.exp (frequency j * t)) i) = 0) :
    ∀ i j, coeff i = coeff j := by
  obtain ⟨i₀, j₀, hdiff⟩ := hvalues
  let weight (t : ℝ) (i : I) := amplitude i * Real.exp (frequency i * t)
  have hw (t : ℝ) (i : I) : 0 < weight t i := mul_pos (hamp i) (Real.exp_pos _)
  have hden (t : ℝ) : (∑ i, weight t i) ≠ 0 :=
    (show 0 < ∑ i, weight t i from (hw t i₀).trans_le
      (Finset.single_le_sum (fun j _ => (hw t j).le) (Finset.mem_univ i₀))).ne'
  let a (p : I × I) := (coeff p.1 - coeff p.2) * (values p.1 - values p.2) * amplitude p.1 * amplitude p.2
  have hp (t : ℝ) (ht : t ∈ U) :
      (∑ p ∈ increasingKeyPairs I, a p * Real.exp ((frequency p.1 + frequency p.2) * t)) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (sum_pair_difference_zero coeff values (weight t) (hden t) (hvanish t ht))
    intro p _
    simp only [a, weight, add_mul (frequency p.1) (frequency p.2), Real.exp_add]
    ring
  have hzero := exponential_coefficients_eq_zero (increasingKeyPairs I)
    (fun p => frequency p.1 + frequency p.2) a hopen hne hpairs hp
  have hcross (i j : I) (hij : i < j) (hv : values i ≠ values j) : coeff i = coeff j := by
    have hmem : (i, j) ∈ increasingKeyPairs I := by simp [increasingKeyPairs, hij]
    have hprod : (coeff i - coeff j) * (values i - values j) * amplitude i * amplitude j = 0 :=
      hzero (i, j) hmem
    have h₁ := (mul_eq_zero.mp hprod).resolve_right (hamp j).ne'
    have h₂ := (mul_eq_zero.mp h₁).resolve_right (hamp i).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right (sub_ne_zero.mpr hv))
  have hneq (i j : I) (hv : values i ≠ values j) : coeff i = coeff j := by
    rcases lt_or_gt_of_ne (fun h : i = j => hv (congrArg values h)) with hh | hh
    · exact hcross i j hh hv
    · exact (hcross j i hh (Ne.symm hv)).symm
  intro i j
  by_cases heq : values i = values j
  · by_cases hi : values i = values i₀
    · have hi' : values i ≠ values j₀ := fun hh => hdiff (hi.symm.trans hh)
      exact (hneq i j₀ hi').trans (hneq j j₀ (fun h => hi' (heq.trans h))).symm
    · exact (hneq i i₀ hi).trans (hneq j i₀ (fun h => hi (heq.trans h))).symm
  · exact hneq i j heq

/-- Omitting the reference key leaves a linearly independent family on
every nonempty open subinterval of the query line. -/
theorem centered_exponential_tail_coefficients_eq_zero {m : ℕ}
    (frequency amplitude values : Fin (m + 1) → ℝ) (coeff : Fin m → ℝ)
    {U : Set ℝ} (hopen : IsOpen U) (hne : U.Nonempty) (hamp : ∀ i, 0 < amplitude i)
    (hvalues : ∃ i j, values i ≠ values j)
    (hpairs : Set.InjOn (fun p : Fin (m + 1) × Fin (m + 1) => frequency p.1 + frequency p.2)
      (↑(increasingKeyPairs (Fin (m + 1))) : Set (Fin (m + 1) × Fin (m + 1))))
    (hvanish : ∀ t ∈ U, (∑ i, coeff i *
      centeredWeight values (fun j => amplitude j * Real.exp (frequency j * t)) i.succ) = 0) :
    ∀ i, coeff i = 0 := by
  let full : Fin (m + 1) → ℝ := Fin.cases 0 coeff
  have hf (t : ℝ) (ht : t ∈ U) :
      (∑ i, full i * centeredWeight values (fun j => amplitude j * Real.exp (frequency j * t)) i) = 0 := by
    rw [Fin.sum_univ_succ]
    simpa only [full, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add] using hvanish t ht
  have hconst := constant_relation_centered_exponentials frequency amplitude values full
    hopen hne hamp hvalues hpairs hf
  intro i
  exact hconst i.succ 0

end MatrixComplexity.PreprocessedAttention
