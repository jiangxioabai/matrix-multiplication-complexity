import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-! Interpolation of the scaled numerator in Exact Polynomial Attention, Lemma 3.5. -/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention

open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K]

/-- The weighted moments of an array of dot product scores. -/
def scoreMoment {I : Type*} [Fintype I] (scores weights : I → K) (k : ℕ) : K :=
  ∑ i, scores i ^ k * weights i

/-- The unnormalized readout for a polynomial with coefficients `coeffs`. -/
def finitePolynomialReadout {I : Type*} [Fintype I] (r : ℕ)
    (coeffs : ℕ → K) (scores weights : I → K) : K :=
  ∑ k ∈ Finset.range (r + 1), coeffs k * scoreMoment scores weights k

/-- Scaling all query scores by a scalar is polynomial in that scalar. -/
def scaledNumerator {I : Type*} [Fintype I] (r : ℕ)
    (coeffs : ℕ → K) (scores weights : I → K) : Polynomial K :=
  ∑ k ∈ Finset.range (r + 1), monomial k (coeffs k * scoreMoment scores weights k)

theorem scaledNumerator_degree_lt {I : Type*} [Fintype I] (r : ℕ)
    (cs : ℕ → K) (scores weights : I → K) :
    (scaledNumerator r cs scores weights).degree < ((r + 1 : ℕ) : WithBot ℕ) := by
  have hn : (scaledNumerator r cs scores weights).natDegree ≤ r := by
    unfold scaledNumerator
    apply natDegree_sum_le_of_forall_le
    intro k hk
    exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  exact (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hn)).trans_lt
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self r))

theorem scaledNumerator_coeff {I : Type*} [Fintype I] (r : ℕ)
    (cs : ℕ → K) (scores weights : I → K) {k : ℕ} (hk : k ≤ r) :
    (scaledNumerator r cs scores weights).coeff k = cs k * scoreMoment scores weights k := by
  have hmem : k ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk)
  rw [scaledNumerator, finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem k hmem]
  · simp
  · intro i _ hi
    simp [coeff_monomial, hi]

theorem scaledNumerator_eval {I : Type*} [Fintype I] (r : ℕ)
    (cs : ℕ → K) (scores weights : I → K) (x : K) :
    (scaledNumerator r cs scores weights).eval x =
      finitePolynomialReadout r cs (fun i => x * scores i) weights := by
  simp only [scaledNumerator, finitePolynomialReadout, scoreMoment, eval_finsetSum,
    eval_monomial, mul_pow, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Replacing the kernel requires a fixed linear combination of its scaled
readouts at `r+1` distinct nodes, provided all source coefficients are nonzero.
The combination is independent of the number of scores and their values. -/
theorem exists_kernel_change_weights (r : ℕ) (nodes : Fin (r + 1) → K)
    (hnodes : Function.Injective nodes) (source target : ℕ → K)
    (hsource : ∀ k ≤ r, source k ≠ 0) :
    ∃ nodeWeight : Fin (r + 1) → K,
      ∀ {I : Type} [Fintype I] (scores values : I → K),
        finitePolynomialReadout r target scores values =
          ∑ t, nodeWeight t * finitePolynomialReadout r source (fun i => nodes t * scores i) values := by
  classical
  let basis := Lagrange.basis Finset.univ nodes
  refine ⟨fun t => ∑ k ∈ Finset.range (r + 1),
    (target k / source k) * (basis t).coeff k, ?_⟩
  intro I _ scores values
  let f := scaledNumerator r source scores values
  have hd : f.degree < ((Finset.univ : Finset (Fin (r + 1))).card : WithBot ℕ) := by
    simpa [f] using scaledNumerator_degree_lt r source scores values
  have hinterp := Lagrange.eq_interpolate (f := f) (s := Finset.univ)
    (v := nodes) hnodes.injOn hd
  have hc (k : ℕ) (hk : k ∈ Finset.range (r + 1)) :
      source k * scoreMoment scores values k =
        ∑ t, f.eval (nodes t) * (basis t).coeff k := by
    have h := congrArg (fun p : Polynomial K => p.coeff k) hinterp
    simpa only [f, basis, scaledNumerator_coeff r source scores values
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), Lagrange.interpolate_apply,
      finsetSum_coeff, coeff_C_mul] using h
  calc
    finitePolynomialReadout r target scores values =
        ∑ k ∈ Finset.range (r + 1),
          (target k / source k) * (source k * scoreMoment scores values k) := by
      unfold finitePolynomialReadout
      apply Finset.sum_congr rfl
      intro k hk
      rw [← mul_assoc, div_mul_cancel₀ _ (hsource k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))]
    _ = ∑ k ∈ Finset.range (r + 1), ∑ t,
          (target k / source k) * (f.eval (nodes t) * (basis t).coeff k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hc k hk, Finset.mul_sum]
    _ = ∑ t, (∑ k ∈ Finset.range (r + 1),
          (target k / source k) * (basis t).coeff k) * f.eval (nodes t) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by simp only [f, scaledNumerator_eval]

end MatrixComplexity.ExactPolynomialAttention
