import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-!
# Independence of distinct exponential frequencies on an open set

Differentiating a vanishing combination and subtracting a fixed frequency
times the original combination removes one summand. This works locally on
the original open set.
-/

namespace MatrixComplexity.PreprocessedAttention

open Filter Set
open scoped Topology

theorem exponential_coefficients_eq_zero {I : Type*} [DecidableEq I]
    (s : Finset I) (frequency coefficient : I → ℝ) {U : Set ℝ}
    (hopen : IsOpen U) (hne : U.Nonempty) (hfreq : Set.InjOn frequency (↑s : Set I))
    (hvanish : ∀ t ∈ U, (∑ i ∈ s, coefficient i * Real.exp (frequency i * t)) = 0) :
    ∀ i ∈ s, coefficient i = 0 := by
  induction s using Finset.induction_on generalizing coefficient with
  | empty => simp
  | @insert a s ha ih =>
    let shifted (i : I) := (frequency i - frequency a) * coefficient i
    have hshift (t : ℝ) (ht : t ∈ U) :
        (∑ i ∈ s, shifted i * Real.exp (frequency i * t)) = 0 := by
      have hdr (i : I) : HasDerivAt (fun u : ℝ => coefficient i * Real.exp (frequency i * u))
          (frequency i * (coefficient i * Real.exp (frequency i * t))) t := by
        have harg : HasDerivAt (fun u : ℝ => frequency i * u) (frequency i) t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul (frequency i)
        have h := ((Real.hasDerivAt_exp (frequency i * t)).comp t harg).const_mul (coefficient i)
        convert h using 1 <;> first | rfl | ring
      have heq : (fun u : ℝ => ∑ i ∈ insert a s, coefficient i * Real.exp (frequency i * u))
          =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
        filter_upwards [hopen.mem_nhds ht] with u hu
        exact hvanish u hu
      have hderiv := HasDerivAt.fun_sum (u := insert a s) (fun i _ => hdr i)
      have hsum : (∑ i ∈ insert a s, frequency i * (coefficient i * Real.exp (frequency i * t))) = 0 := by
        rw [← hderiv.deriv, heq.deriv_eq, deriv_const]
      have htotal : (∑ i ∈ insert a s, shifted i * Real.exp (frequency i * t)) = 0 := by
        calc
          _ = (∑ i ∈ insert a s, frequency i * (coefficient i * Real.exp (frequency i * t))) -
                frequency a * (∑ i ∈ insert a s, coefficient i * Real.exp (frequency i * t)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i _
            dsimp only [shifted]
            ring
          _ = 0 := by rw [hsum, hvanish t ht, mul_zero, sub_zero]
      simpa only [Finset.sum_insert ha, shifted, sub_self, zero_mul, zero_add] using htotal
    have hfreqTail : Set.InjOn frequency (↑s : Set I) := by
      intro x hx y hy hxy
      exact hfreq (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) hxy
    have hs (i : I) (hi : i ∈ s) : coefficient i = 0 := by
      have hfrac := ih shifted hfreqTail hshift i hi
      have hne_freq : frequency i - frequency a ≠ 0 := by
        intro heq
        have hia := hfreq (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) (sub_eq_zero.mp heq)
        exact ha (hia ▸ hi)
      exact (mul_eq_zero.mp hfrac).resolve_left hne_freq
    obtain ⟨t, ht⟩ := hne
    have hhead := hvanish t ht
    rw [Finset.sum_insert ha] at hhead
    have ht0 : (∑ i ∈ s, coefficient i * Real.exp (frequency i * t)) = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hs i hi, zero_mul])
    rw [ht0, add_zero] at hhead
    have hc : coefficient a = 0 := (mul_eq_zero.mp hhead).resolve_right (Real.exp_pos _).ne'
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hc
    · exact hs i hi

end MatrixComplexity.PreprocessedAttention
