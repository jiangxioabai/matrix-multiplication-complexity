import MatrixComplexityLean.KernelInterpolation
import MatrixComplexityLean.PolynomialKernelFeatures

/-!
# Polarizing products with repeated slots

Interpolation of a first derivative suffices. At each degree we obtain a
finite list of weights and linear forms independent of the ambient dimension.
-/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention

open Polynomial

private theorem linear_term (k : ℕ) :
    ∃ w : Fin (k+2) → ℝ, ∀ a b : ℝ,
      a * b^k = ∑ t, w t * ((t.val : ℝ)*a + b)^(k+1) := by
  classical
  let v : Fin (k+2) → ℝ := fun i => i.val
  have h : Function.Injective v := fun i j e => Fin.ext (Nat.cast_injective e)
  let l := Lagrange.basis Finset.univ v
  let D : Polynomial ℝ → ℝ := fun p => (derivative p).eval 0
  refine ⟨fun t => D (l t) / (↑k+1),fun a b => ?_⟩
  let p : Polynomial ℝ := (X*C a + C b)^(k+1)
  have hn : p.natDegree ≤ k+1 := by
    apply natDegree_pow_le.trans
    have hh : (X*C a + C b).natDegree ≤ 1 := by
      apply (natDegree_add_le _ _).trans
      exact max_le (natDegree_mul_le.trans (by simp)) (by simp)
    simpa using Nat.mul_le_mul_right (k+1) hh
  have hd : p.degree < ((Finset.univ : Finset (Fin (k+2))).card : WithBot ℕ) := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hn))
  have e := Lagrange.eq_interpolate (f := p) (s := Finset.univ) (v := v) h.injOn hd
  have hs : D p = ∑ t, p.eval (v t) * D (l t) := by
    simpa [D,Lagrange.interpolate_apply,l,derivative_sum,eval_finsetSum] using congrArg D e
  have hv : D p = (↑k+1)*(a * b^k) := by
    simp [D,p,derivative_pow]
    ring
  rw [hv] at hs
  have hk : (k:ℝ) + 1 ≠ 0 := by positivity
  apply (mul_left_cancel₀ hk)
  rw [hs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [← mul_assoc,mul_div_cancel₀ _ hk,mul_comm]
  simp [p,v]
  left; rw [mul_comm a]

/-- Repeated indices are allowed. For a fixed degree the number of terms
is a constant. -/
theorem polarize (k : ℕ) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (u : Fin m → Fin k → ℝ), ∀ x : Fin k → ℝ,
      (∏ i, x i) = ∑ t, w t * (∑ i, u t i * x i)^k := by
  induction k with
  | zero => exact ⟨1,fun _ => 1,fun _ _ => 0,fun _ => by simp⟩
  | succ k ih =>
    obtain ⟨m,w,u,he⟩ := ih
    obtain ⟨c,hc⟩ := linear_term k
    let e := finProdFinEquiv (m := m) (n := k+2)
    refine ⟨m*(k+2),fun t => w (e.symm t).1 * c (e.symm t).2,
      fun t => Fin.cons (α := fun _ => ℝ) ((e.symm t).2.val:ℝ) (u (e.symm t).1),?_⟩
    intro x
    rw [Fin.prod_univ_succ,he,← Equiv.sum_comp e,Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm,hc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Equiv.symm_apply_apply,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc]

end MatrixComplexity.ExactPolynomialAttention
