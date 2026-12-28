import MatrixComplexityLean.CircuitEssentialInputs
import MatrixComplexityLean.PolynomialAttentionCircuit

/-!
# The attention map and the input count on every open domain

The two witnesses for a query or key coordinate differ only at
that coordinate. A single active value isolates the corresponding
kernel weight. The identity theorem transports the witnesses to an
arbitrary regular domain, without evaluating its circuit outside it.
-/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention

open CircuitWork Set Filter
open scoped Topology

abbrev Rows (N d : ℕ) := Fin N × Fin d
abbrev Inputs (N d : ℕ) := (Rows N d ⊕ Rows N d) ⊕ Fin N

variable {N d r s : ℕ}

def qPort (i : Fin N) (u : Fin d) : Inputs N d := .inl (.inl (i,u))
def kPort (j : Fin N) (u : Fin d) : Inputs N d := .inl (.inr (j,u))
def vPort (j : Fin N) : Inputs N d := .inr j

def score (z : Data (Inputs N d)) (i j : Fin N) : ℝ :=
  ∑ u, z (qPort i u) * z (kPort j u)

def readout (N d : ℕ) (p : ℝ → ℝ) (z : Data (Inputs N d)) (i : Fin N) : ℝ :=
  ∑ j, p (score z i j) * z (vPort j)

def numerator (N d r : ℕ) := readout N d (expTaylor r)

def denominator (N d r : ℕ) (z : Data (Inputs N d)) (i : Fin N) : ℝ :=
  ∑ j, expTaylor r (score z i j)

def attention (N d r : ℕ) (z : Data (Inputs N d)) (i : Fin N) : ℝ :=
  numerator N d r z i / denominator N d r z i

theorem denominator_pos [NeZero N] (hr : Even r) (z : Data (Inputs N d)) (i : Fin N) :
    0 < denominator N d r z i := expTaylor_denominator_pos hr (score z i)

theorem score_degree (i j : Fin N) :
    LineDegree (fun z : Data (Inputs N d) => score z i j) 2 := by
  exact LineDegree.total Finset.univ (fun u z => z (qPort i u) * z (kPort j u))
    (fun u _ => (LineDegree.coord _).mul (LineDegree.coord _))

theorem weight_degree (i j : Fin N) :
    LineDegree (fun z : Data (Inputs N d) => expTaylor r (score z i j)) (2*r) := by
  simp only [expTaylor, div_eq_mul_inv]
  apply LineDegree.total (Finset.range (r+1)) (fun (k : ℕ) z => score z i j ^ k * (k.factorial : ℝ)⁻¹)
  intro k hk
  have h := Finset.mem_range.mp hk
  exact (((score_degree (d := d) i j).pow k).mul (LineDegree.const _)).mono (by omega)

theorem numerator_degree (i : Fin N) :
    LineDegree (fun z => numerator N d r z i) (2*r+1) :=
  LineDegree.total Finset.univ (fun j z => expTaylor r (score z i j) * z (vPort j))
    (fun j _ => (weight_degree _ _).mul (LineDegree.coord _))

theorem denominator_degree (i : Fin N) :
    LineDegree (fun z => denominator N d r z i) (2*r) :=
  LineDegree.total Finset.univ (fun j z => expTaylor r (score z i j)) (fun j _ => weight_degree _ _)

theorem attention_analytic [NeZero N] (hr : Even r) (i : Fin N) :
    LineAnalytic (fun z => attention N d r z i) := by
  intro b x t ht
  exact ((numerator_degree (r := r) i).analytic b x t ht).div
    ((denominator_degree (r := r) i).analytic b x t ht) (denominator_pos hr _ _).ne'

@[simp] theorem expTaylor_zero (r : ℕ) : expTaylor r 0 = 1 := by
  rw [expTaylor, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · simp

theorem expTaylor_one (hr : 1 ≤ r) : 1 < expTaylor r 1 := by
  have he : expTaylor 1 1 = 2 := by norm_num [expTaylor, Finset.sum_range_succ]
  refine lt_of_lt_of_le (b := expTaylor 1 1) (by rw [he]; norm_num) ?_
  unfold expTaylor
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
  intro k _ _
  positivity

private def exampleInput (i j : Fin N) (u : Fin d) (a b : ℝ) : Data (Inputs N d) :=
  Sum.elim (Sum.elim (fun p => if p = (i,u) then a else 0)
    (fun p => if p = (j,u) then b else 0)) (fun l => if l = j then 1 else 0)

private theorem spike_result [NeZero N] (hr : Even r) (j i : Fin N) (z : Data (Inputs N d))
    (c : ℝ) (hs : ∀ l, score z i l = if l = j then c else 0)
    (hv : ∀ l, z (vPort l) = if l = j then 1 else 0) :
    attention N d r z i = expTaylor r c / (expTaylor r c + (N:ℝ) - 1) := by
  have hden : denominator N d r z i = expTaylor r c + (N:ℝ) - 1 := by
    have e (l : Fin N) : expTaylor r (score z i l) =
        (if l = j then expTaylor r c - 1 else 0) + 1 := by
      by_cases h : l=j <;> simp [hs, h]
    simp [denominator, e, Finset.sum_add_distrib]
    ring
  rw [attention, hden]
  simp [numerator, readout, hv, hs]

private theorem example_result [NeZero N] (hr : Even r) (i j : Fin N) (u : Fin d) (a b : ℝ) :
    attention N d r (exampleInput i j u a b) i =
      expTaylor r (a*b) / (expTaylor r (a*b) + (N:ℝ) - 1) := by
  apply spike_result hr j
  · intro l
    by_cases h : l = j <;> simp [h, score, qPort, kPort, exampleInput, ite_mul, mul_ite]
  · intro l; rfl

private theorem one_ne_zero_weight (hN : 2 ≤ N) (hr : 1 ≤ r) :
    expTaylor r 1 / (expTaylor r 1 + (N:ℝ) - 1) ≠
      expTaylor r 0 / (expTaylor r 0 + (N:ℝ) - 1) := by
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  have h1 := expTaylor_one hr
  rw [expTaylor_zero]
  intro he
  have hm := (div_eq_div_iff (by linarith) (by linarith)).mp he
  nlinarith [mul_pos (sub_pos.mpr hn) (sub_pos.mpr h1)]

private def singleValue (d : ℕ) (j : Fin N) : Data (Inputs N d) :=
  Sum.elim (fun _ => 0) (fun l => if l = j then 1 else 0)

private theorem singleValue_result [NeZero N] (hr : Even r) (i j : Fin N) :
    attention N d r (singleValue d j) i = 1 / (N:ℝ) := by
  simpa using spike_result hr j i (singleValue d j) 0
    (fun l => by simp [score, singleValue, qPort]) (fun l => rfl)

theorem attention_fanin {U : Set (Data (Inputs N d))} {b : Data (Inputs N d)}
    (hN : 2 ≤ N) (hr : Even r) (hr' : 1 ≤ r) (hu : U ∈ 𝓝 b)
    (hc : EAC U (attention N d r) s) : 2*(N*d)+N ≤ 2*s := by
  letI : NeZero N := ⟨by omega⟩
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  rw [show 2*(N*d)+N = Fintype.card (Inputs N d) by simp [Inputs, Rows, two_mul]]
  apply fanin_bound hu hc (attention_analytic hr)
  · intro j i
    refine ⟨singleValue d j, ?_⟩
    rw [singleValue_result hr]
    have h0 : 0 < 1 / (N:ℝ) := by positivity
    have h1 : 1 / (N:ℝ) < 1 := (div_lt_one (by linarith)).mpr hn
    cases i with
    | inl i => exact h0.ne'
    | inr l =>
      change _ ≠ if l = j then 1 else 0
      split
      · exact h1.ne
      · exact h0.ne'
  · rintro ((⟨i,u⟩ | ⟨j,u⟩) | j)
    · refine ⟨i, exampleInput i 0 u 1 1, exampleInput i 0 u 0 1, ?_, ?_⟩
      · rintro ((p|p)|l) h <;> simp_all only [ne_eq, Sum.inl.injEq, exampleInput, Sum.elim_inl,
          Sum.elim_inr, if_neg, if_false]
      · simpa only [example_result hr, one_mul, zero_mul] using one_ne_zero_weight hN hr'
    · refine ⟨0, exampleInput 0 j u 1 1, exampleInput 0 j u 1 0, ?_, ?_⟩
      · rintro ((p|p)|l) h <;> simp_all only [ne_eq, Sum.inl.injEq, Sum.inr.injEq, exampleInput,
          Sum.elim_inl, Sum.elim_inr, if_neg, if_false]
      · simpa only [example_result hr, one_mul, mul_zero] using one_ne_zero_weight hN hr'
    · refine ⟨j, singleValue d j, fun _ => 0, ?_, ?_⟩
      · rintro (p|l) h <;> simp_all only [ne_eq, Sum.inr.injEq, singleValue, Sum.elim_inl,
          Sum.elim_inr, if_neg, if_false]
      · rw [singleValue_result hr]
        have hz : attention N d r (fun _ => 0) j = 0 := by simp [attention, numerator, readout]
        rw [hz]
        positivity

end MatrixComplexity.ExactPolynomialAttention
