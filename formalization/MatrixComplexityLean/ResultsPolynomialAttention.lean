import MatrixComplexityLean.PolynomialAttentionCrossover
import MatrixComplexityLean.PolynomialMomentsComparison
import MatrixComplexityLean.PolynomialSoftmax

/-!
# The Arithmetic Complexity of Exact Polynomial Attention

The comparison with global one-channel softmax uses the proof of
Corollary 2 supplied by PolynomialSoftmax. The conditional numerical
formulas retain the paper's Hypothesis 2.3.
-/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention

open AsymptoticCosts DeltaRule CircuitWork Filter Set
open scoped Topology

variable {a : ℝ} {r σ : ℕ}

theorem softmax_exponent (ha : 0 < a) (ha' : a ≤ 1) :
    softmaxGamma a = rectangularRankExponent a := by
  have h := softmax_corollary a ha ha'
  rw [rankOmega_unitOuter ha.le] at h
  exact (tendsto_logRatio_of_upper_lower h.upper h.lower).limsup_eq

theorem quadratic_comparison (H : Hypothesis23)
    (ha : 0 < a) (ha' : a < 1) : gamma 2 a < softmaxGamma a := by
  rw [softmax_exponent ha ha'.le]
  exact quadratic_smaller H ha ha'

theorem quadratic_endpoint (H : Hypothesis23) :
    gamma 2 1 = 9/4 ∧ softmaxGamma 1 = 9/4 := by
  rw [quadratic_formula H zero_lt_one le_rfl, softmax_exponent zero_lt_one le_rfl,
    middle_greater H le_rfl]
  norm_num

theorem at_most_score_order (hr : Even r) (hr' : 0 < r) (ha : 0 < a) :
    gamma r a ≤ rectangularRankExponent a :=
  (normalized_upper hr (score_order _ ha.le)).logExponent_le (cost_pos hr hr' a)

/-- Corollary 6.3. The stronger square statement, including its
two-sided power growth, is recorded separately as square_exact. -/
theorem complexity_landscape (hr : Even r) (hr' : 2 ≤ r)
    (ha : 0 < a) (ha' : a ≤ 1) :
    gamma r a ≤ softmaxGamma a ∧ gamma r 1 = rankOmega 1 1 1 ∧
    (Hypothesis23 → 4 ≤ r → a < alpha r → gamma 2 a < gamma r a ∧ gamma r a < softmaxGamma a) := by
  rw [softmax_exponent ha ha', rankOmega_unitOuter zero_le_one]
  refine ⟨at_most_score_order hr (by omega) ha,(square_exact hr hr').2,?_⟩
  intro H hr4 h
  obtain ⟨σ,hσ⟩ := hr
  rw [← two_mul] at hσ
  subst r
  exact low_width_separation H (by omega) ha h

def critical (a : ℝ) := {r : ℕ | Even r ∧ 0 < r ∧ gamma r a = softmaxGamma a}

/-- Appendix B.2. The least element generates the entire final
segment within the positive even integers. -/
theorem critical_degrees (ha : 0 < a) (ha' : a ≤ 1) :
    critical a = ∅ ∨ ∃ l ∈ critical a, ∀ r, r ∈ critical a ↔ Even r ∧ l ≤ r := by
  classical
  rcases (critical a).eq_empty_or_nonempty with h|h
  · exact Or.inl h
  right
  let l := Nat.find (show ∃ r, r ∈ critical a from h)
  have hl : l ∈ critical a := Nat.find_spec h
  refine ⟨l,hl,fun r => ⟨fun hr => ⟨hr.1,Nat.find_min' h hr⟩,?_⟩⟩
  rintro ⟨hr,hle⟩
  have hr' := hl.2.1.trans_le hle
  have hu := (at_most_score_order hr hr' ha).trans_eq (softmax_exponent ha ha').symm
  have hd := gamma_mono hl.1 hl.2.1 hr hle ha
  exact ⟨hr,hr',le_antisymm hu (hl.2.2.symm.trans_le hd)⟩

theorem critical_square :
    IsLeast (critical 1) 2 ∧ ∀ r : ℕ, Even r → 0 < r → r ∈ critical 1 := by
  have h (r : ℕ) (he : Even r) (hp : 0 < r) : r ∈ critical 1 := by
    have hr : 2 ≤ r := by obtain ⟨s,hs⟩ := he; omega
    exact ⟨he,hp,(square_exact he hr).2.trans (softmax_exponent zero_lt_one le_rfl).symm⟩
  refine ⟨⟨h 2 (by decide) (by decide),?_⟩,h⟩
  intro r hr
  obtain ⟨s,hs⟩ := hr.1
  have := hr.2.1
  omega

theorem critical_necessary (H : Hypothesis23)
    (ha : 0 < a) (ha' : a < 1) (hr : r ∈ critical a) :
    2 * max 2 ⌈(2*(Real.sqrt 2 - 1))/a⌉₊ ≤ r := by
  obtain ⟨he,hpos,heq⟩ := hr
  obtain ⟨σ,hs⟩ := he
  rw [← two_mul] at hs
  subst r
  have hσ : 2 ≤ σ := by
    by_contra h
    have hh : σ = 1 := by omega
    subst σ
    exact (quadratic_comparison H ha ha').ne heq
  have hα : alpha (2*σ) ≤ a := by
    by_contra! h
    have hL := (low_width_separation H hσ ha h).2
    rw [← softmax_exponent ha ha'.le] at hL
    exact hL.ne heq
  have hp : 0 < (σ:ℝ) := by positivity
  rw [alpha_eq,div_le_iff₀ hp,mul_comm] at hα
  exact Nat.mul_le_mul_left _ (max_le hσ (Nat.ceil_le.mpr ((div_le_iff₀ ha).mpr hα)))

/-- The limit in degree exists. No assertion of equality with
the softmax exponent or attainment at a finite degree is made. -/
theorem degree_limit (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ L, Tendsto (fun j : ℕ => gamma (2*(j+1)) a) atTop (𝓝 L) ∧
      L ≤ rectangularRankExponent a ∧ (Hypothesis23 → 1+5*a/4 ≤ L) := by
  let g := fun j : ℕ => gamma (2*(j+1)) a
  have hm : Monotone g := fun i j h => gamma_mono (even_two_mul _) (by omega)
    (even_two_mul _) (by omega) ha
  have hub (i : ℕ) : g i ≤ rectangularRankExponent a := at_most_score_order (even_two_mul _) (by omega) ha
  have hb : BddAbove (range g) := ⟨_,forall_mem_range.mpr hub⟩
  refine ⟨⨆ i, g i, tendsto_atTop_ciSup hm hb, ciSup_le hub, ?_⟩
  intro H
  let j := ⌈1/a⌉₊
  have hj : (1:ℝ) ≤ (j:ℝ)*a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hmax : 1-((2*(j+1)-2:ℕ):ℝ)*a ≤ a := by
    rw [show 2*(j+1)-2=2*j by omega]
    push_cast
    linarith
  have h := (gamma_bounds (by omega : 0<j+1) ha ha').1
  rw [lower_explicit H _ ha, max_eq_right hmax, show a^2/(4*a)=a/4 by field_simp] at h
  exact le_trans (by unfold g; linarith : 1+5*a/4 ≤ g j) (le_ciSup hb j)

end MatrixComplexity.ExactPolynomialAttention
