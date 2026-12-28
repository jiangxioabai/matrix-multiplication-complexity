import MatrixComplexityLean.PolynomialAttentionComparison
import MatrixComplexityLean.KernelInterpolation

/-! # Kernel change by scaled calls to the very same numerator circuit -/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention

open CircuitWork ArithmeticFormula Set

variable {N d r s : ℕ}

def scaleQueries (c : ℝ) (z : Data (Inputs N d)) : Data (Inputs N d) :=
  Sum.elim (Sum.elim (fun p => c * z (.inl (.inl p))) (fun p => z (.inl (.inr p))))
    (fun j => z (.inr j))

theorem score_scale (c : ℝ) (z : Data (Inputs N d)) (i j : Fin N) :
    score (scaleQueries c z) i j = c * score z i j := by
  simp [score, qPort, kPort, scaleQueries, Finset.mul_sum, mul_assoc]

theorem df_scaleQueries (c : ℝ) (N d : ℕ) : DF (scaleQueries (N := N) (d := d) c) (2*(N*d)+N) := by
  have h := df_scale (Sum.elim (Sum.elim (fun _ => c) (fun _ => 1)) (fun _ => 1))
    (id : Inputs N d → Inputs N d)
  rw [show Fintype.card (Inputs N d) = 2*(N*d)+N by simp [Inputs, Rows, two_mul]] at h
  apply h.congr
  rintro z ((p|p)|j) <;> simp [scaleQueries]

def changeCost (r N d s : ℕ) := (r+1)*(2*(N*d)+N+s) + N*((r+1)*2)

def polyFunction (r : ℕ) (w : ℕ → ℝ) (x : ℝ) := ∑ k ∈ Finset.range (r+1), w k * x^k

theorem polyFunction_finite (r : ℕ) (w : ℕ → ℝ) (u v : Fin N → ℝ) :
    (∑ j, polyFunction r w (u j) * v j) = finitePolynomialReadout r w u v := by
  simp only [polyFunction, finitePolynomialReadout, scoreMoment, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

def reciprocalFactorial (k : ℕ) := (k.factorial : ℝ)⁻¹

theorem expTaylor_eq_polyFunction (r : ℕ) : expTaylor r = polyFunction r reciprocalFactorial := by
  funext x
  simp [expTaylor, polyFunction, reciprocalFactorial, div_eq_mul_inv, mul_comm]

theorem df_change (h : DF (numerator N d r) s) (w : ℕ → ℝ) :
    DF (readout N d (polyFunction r w)) (changeCost r N d s) := by
  let f := fun i : Fin (r+1) => (i.val : ℝ)
  have hi : Function.Injective f := fun i j e => Fin.ext (Nat.cast_injective e)
  obtain ⟨a,ha⟩ := exists_kernel_change_weights r f hi reciprocalFactorial w
    (fun k _ => inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  have hpar := df_parallel (fun i z => numerator N d r (scaleQueries (f i) z))
    (fun i => (df_scaleQueries (f i) N d).thenDo h)
  let p := fun i : Fin N => Formula.total (fun t : Fin (r+1) =>
    Formula.binary .mul (.scalar (a t)) (.read (t,i)))
  have hp := df_formula_bound p (f := fun x i => ∑ t, a t * x (t,i))
    (s := (r+1)*2) (fun x i => by simp [p, Formula.value, Operation.value]) (by
      intro i
      simpa only [Fintype.card_fin] using
        Formula.total_bound (fun t : Fin (r+1) => Formula.binary .mul (.scalar (a t)) (.read (t,i)))
          (s := 1) (fun _ => le_rfl))
  rw [Fintype.card_fin] at hp
  apply (hpar.thenDo hp).congr
  intro z i
  simp only [numerator, readout, score_scale, expTaylor_eq_polyFunction]
  rw [polyFunction_finite, ha]
  apply Finset.sum_congr rfl
  intro t _
  rw [polyFunction_finite]
  rfl

/-- Lemma 3.5, with the target polynomial represented by its actual coefficients. -/
theorem df_polynomial_kernel (h : DF (numerator N d r) s) (p : Polynomial ℝ) (hp : p.natDegree ≤ r) :
    DF (readout N d (fun x => p.eval x)) (changeCost r N d s) := by
  have he : (fun x => p.eval x) = polyFunction r p.coeff :=
    funext (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp))
  rw [he]
  exact df_change h _

theorem df_lower_degree {l : ℕ} (hl : l ≤ r) (h : DF (numerator N d r) s) :
    DF (numerator N d l) (changeCost r N d s) := by
  let w := fun k => if k ≤ l then reciprocalFactorial k else 0
  have he : expTaylor l = polyFunction r w := by
    rw [expTaylor_eq_polyFunction]
    funext x
    unfold polyFunction
    symm
    apply Finset.sum_congr_of_eq_on_inter
    · intro k hk hn
      simp [w, show ¬ k ≤ l from fun h => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))]
    · intro k hk hn
      exact False.elim (hn (Finset.range_mono (Nat.succ_le_succ hl) hk))
    · intro k _ hk
      simp [w, Nat.le_of_lt_succ (Finset.mem_range.mp hk)]
  rw [numerator, he]
  exact df_change h _

def kernelFactor (r : ℕ) := (r+1)*(2+simulationFactor r) + 2*((r+1)*2)

theorem changeCost_le (r : ℕ) (hf : 2*(N*d)+N ≤ 2*s) :
    changeCost r N d (simulationFactor r * s) ≤ kernelFactor r * s := by
  unfold changeCost kernelFactor
  rw [Nat.add_mul _ _ s, Nat.mul_assoc (r+1) _ s, Nat.add_mul 2 _ s]
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hf _)
  · exact (Nat.mul_le_mul_right _ (show N ≤ 2*s by omega)).trans_eq (by ring)

theorem local_kernel {U : Set (Data (Inputs N d))} (hN : 2 ≤ N)
    (hr : Even r) (hr' : 1 ≤ r) (ho : IsOpen U) (hu : U.Nonempty)
    (hc : EAC U (attention N d r) s) (p : Polynomial ℝ) (hp : p.natDegree ≤ r) :
    DF (readout N d (fun x => p.eval x)) (kernelFactor r * s) := by
  have H := df_polynomial_kernel (local_to_polynomial hN hr hr' ho hu hc) p hp
  obtain ⟨b,hb⟩ := hu
  exact H.mono (changeCost_le _ (attention_fanin hN hr hr' (ho.mem_nhds hb) hc))

theorem degree_monotone {l : ℕ} (hN : 2 ≤ N) (hr : Even r) (hr' : 1 ≤ r)
    (hl : Even l) (hle : l ≤ r) (d : ℕ) :
    C N d l ≤ (2*kernelFactor r+2)*C N d r := by
  letI : NeZero N := ⟨by omega⟩
  have H := C_attained (N := N) hr d
  have hf := attention_fanin (b := 0) hN hr hr' Filter.univ_mem H
  have H' := (df_lower_degree hle (local_to_polynomial hN hr hr' isOpen_univ univ_nonempty H)).mono
    (changeCost_le _ hf)
  apply (minimumEAC_le (global_of_numerator hl H')).trans
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

end MatrixComplexity.ExactPolynomialAttention
