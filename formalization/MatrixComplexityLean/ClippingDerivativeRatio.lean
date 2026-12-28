import MatrixComplexityLean.ClippingGramIdentities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FieldSimp

/-!
# Recovering the hidden product from derivatives of a clipped entry

Differentiation in the auxiliary scalar and in an entry of the added
matrix gives the same clipping factor. Their ratio cancels that factor.
-/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping

open scoped Matrix

variable {I J K : Type*} [Fintype I] [Fintype J]

theorem hasDerivAt_frobeniusSq_line (H D : Matrix I J ℝ) :
    HasDerivAt (fun t : ℝ => frobeniusSq (H + t • D)) (2 * frobeniusPair H D) 0 := by
  have hentry (i : I) (j : J) : HasDerivAt (fun t : ℝ => ((H + t • D) i j) ^ 2)
      (2 * (H i j * D i j)) 0 := by
    have hlin := ((hasDerivAt_id' (0 : ℝ)).mul_const (D i j)).const_add (H i j)
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc] using! hlin.pow 2
  have hsum : HasDerivAt (fun t : ℝ => ∑ i, ∑ j, ((H + t • D) i j) ^ 2)
      (∑ i, ∑ j, 2 * (H i j * D i j)) 0 :=
    HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ => hentry i j))
  simpa only [frobeniusSq, frobeniusPair, Finset.mul_sum] using hsum

private def clipRate (q : ℝ) : ℝ := -((Real.sqrt q) ^ 3)⁻¹

private theorem hasDerivAt_two_div_sqrt {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun x : ℝ => 2 / Real.sqrt x) (clipRate q) q := by
  have hs : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hq)
  have h := (hasDerivAt_const q (2 : ℝ)).div (Real.hasDerivAt_sqrt hq.ne') hs
  convert h using 1
  unfold clipRate
  field_simp [hs]
  <;> ring

private theorem markedDenominator_pos (u : ℝ) (H : Matrix I J ℝ) :
    0 < 4 + u ^ 2 + frobeniusSq H := by
  linarith [sq_nonneg u, frobeniusSq_nonneg H]

theorem hasDerivAt_markedScalar_matrix (u : ℝ) (H D : Matrix I J ℝ) :
    HasDerivAt (fun t : ℝ => markedScalar u (H + t • D))
      (clipRate (4 + u ^ 2 + frobeniusSq H) * (2 * frobeniusPair H D)) 0 := by
  have hd := (hasDerivAt_frobeniusSq_line H D).const_add (4 + u ^ 2)
  have h := HasDerivAt.comp_of_eq (x := (0 : ℝ))
    (hasDerivAt_two_div_sqrt (markedDenominator_pos u H)) hd (by simp)
  exact h

theorem hasDerivAt_markedScalar_auxiliary (u : ℝ) (H : Matrix I J ℝ) :
    HasDerivAt (fun t : ℝ => markedScalar (u + t) H)
      (clipRate (4 + u ^ 2 + frobeniusSq H) * (2 * u)) 0 := by
  have hu := (((hasDerivAt_id' (0 : ℝ)).const_add u).pow 2).const_add (4 : ℝ)
  have hd : HasDerivAt (fun t : ℝ => 4 + (u + t) ^ 2 + frobeniusSq H) (2 * u) 0 := by
    simpa using hu.add_const (frobeniusSq H)
  have h := HasDerivAt.comp_of_eq (x := (0 : ℝ))
    (hasDerivAt_two_div_sqrt (markedDenominator_pos u H)) hd (by simp)
  exact h

theorem markedScalar_auxiliary_deriv_ne_zero {u : ℝ} (hu : 0 < u) (H : Matrix I J ℝ) :
    deriv (fun t : ℝ => markedScalar (u + t) H) 0 ≠ 0 := by
  rw [(hasDerivAt_markedScalar_auxiliary u H).deriv]
  have hS := (Real.sqrt_pos.2 (markedDenominator_pos u H)).ne'
  exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hS))) (mul_ne_zero (by norm_num) hu.ne')

/-- The derivative ratio in equation (4), in any matrix direction. -/
theorem markedScalar_derivative_ratio {u : ℝ} (hu : 0 < u) (H D : Matrix I J ℝ) :
    (u * deriv (fun t : ℝ => markedScalar u (H + t • D)) 0) /
        deriv (fun t : ℝ => markedScalar (u + t) H) 0 = frobeniusPair H D := by
  have hne := markedScalar_auxiliary_deriv_ne_zero hu H
  apply (div_eq_iff hne).mpr
  rw [(hasDerivAt_markedScalar_matrix u H D).deriv,
    (hasDerivAt_markedScalar_auxiliary u H).deriv]
  ring

variable [Fintype K] [DecidableEq K] [DecidableEq J]

theorem frobeniusPair_mul_single (H : Matrix I J ℝ) (B : Matrix I K ℝ) (a : K) (b : J) :
    frobeniusPair H (B * Matrix.single a b (1 : ℝ)) = (Bᵀ * H) a b := by
  unfold frobeniusPair
  calc
    _ = ∑ i, H i b * B i a := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
      · simp
      · intro j _ hj
        rw [Matrix.mul_single_apply_of_ne (1 : ℝ) a b i j hj B, mul_zero]
    _ = _ := by simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]

/-- With `H = H₀ + BZ`, the derivative ratio recovers the indicated entry
of `BᵀH`. The tall case takes `B` here to be the identity. -/
theorem markedScalar_derivative_ratio_mul {u : ℝ} (hu : 0 < u)
    (H₀ : Matrix I J ℝ) (B : Matrix I K ℝ) (Z : Matrix K J ℝ) (a : K) (b : J) :
    (u * deriv (fun t : ℝ => markedScalar u (H₀ + B * (Z + t • Matrix.single a b (1 : ℝ)))) 0) /
        deriv (fun t : ℝ => markedScalar (u + t) (H₀ + B * Z)) 0 = (Bᵀ * (H₀ + B * Z)) a b := by
  rw [← frobeniusPair_mul_single]
  simpa only [Matrix.mul_add, Matrix.mul_smul, add_assoc] using
    markedScalar_derivative_ratio hu (H₀ + B * Z) (B * Matrix.single a b (1 : ℝ))

end MatrixComplexity.PerExampleGradientClipping
