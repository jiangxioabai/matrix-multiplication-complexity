import MatrixComplexityLean.VerificationRealBorderExponent
import MatrixComplexityLean.DeltaBlockRankConnection
import MatrixComplexityLean.DeltaExactRankExponent
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Exact amortized rank lower bound for independent clipping instances

At each level the decomposition of the larger outer product is grouped into
batches and applied to the original inner tensor. The ceiling therefore
adds at most the original rank budget per step.
-/

namespace MatrixComplexity.PerExampleGradientClipping

open DeltaRule MatrixProductVerification MatrixProductVerification.AnalyticRank Set

private theorem amortized_base_le_of_affine_growth {a q r : ℝ} (hq : 1 ≤ q) (hr : 0 ≤ r)
    (g : ℕ → ℝ) (hstart : g 0 ≤ r) (hstep : ∀ k, g (k + 1) ≤ q * g k + r)
    (hlow : ∀ k, a ^ (k + 1) ≤ g k) : a ≤ q := by
  by_contra! hqa
  let b : ℝ := (q + a) / 2
  have hqb : q < b := by dsimp [b]; linarith
  have hba : b < a := by dsimp [b]; linarith
  have hb : 0 < b := by linarith
  have ha : 0 < a := hb.trans hba
  have hgap : 0 < b - q := sub_pos.mpr hqb
  let A : ℝ := max r (r / (b - q))
  have hA : 0 ≤ A := hr.trans (le_max_left _ _)
  have hAr : r ≤ (b - q) * A := by
    simpa only [mul_comm (b - q)] using (div_le_iff₀ hgap).mp (le_max_right r (r / (b - q)))
  have hbound (k : ℕ) : g k ≤ A * b ^ k := by
    induction k with
    | zero => simpa only [pow_zero, mul_one] using hstart.trans (le_max_left r (r / (b - q)))
    | succ k ih =>
      have hpow : 1 ≤ b ^ k := one_le_pow₀ (by linarith)
      have hrest : r ≤ (b - q) * A * b ^ k := hAr.trans (le_mul_of_one_le_right
        (mul_nonneg hgap.le hA) hpow)
      calc
        g (k + 1) ≤ q * g k + r := hstep k
        _ ≤ q * (A * b ^ k) + ((b - q) * A * b ^ k) :=
          add_le_add (mul_le_mul_of_nonneg_left ih (by linarith)) hrest
        _ = A * b ^ (k + 1) := by rw [pow_succ]; ring
  have hratio : 1 < a / b := (one_lt_div hb).mpr hba
  have hbounded (k : ℕ) : (a / b) ^ k ≤ A / a := by
    apply (le_div_iff₀ ha).mpr
    calc
      (a / b) ^ k * a = a ^ (k + 1) / b ^ k := by rw [div_pow, pow_succ]; ring
      _ ≤ A := (div_le_iff₀ (pow_pos hb _)).mpr ((hlow k).trans (hbound k))
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (A / a) hratio
  exact hk.not_ge (hbounded k)

private theorem batchCount_le_rank {h s p r : ℕ} (hs : 0 < s) (hp : 0 < p)
    (D : BatchedCoefficientDecomposition h s p s r) : h ≤ r := by
  let i : Fin s := ⟨0, hs⟩
  let j : Fin p := ⟨0, hp⟩
  let U : Matrix (Fin h) (Fin r) ℝ := fun e k => D.left k (e, (i, j)) * D.right k (e, (j, i))
  let V : Matrix (Fin r) (Fin h) ℝ := fun k e => D.output k (e, (i, i))
  have hUV : U * V = 1 := by
    ext e f
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ k, D.left k (e, (i, j)) * D.right k (e, (j, i)) * D.output k (f, (i, i))) = _
    rw [← D.computes]
    simp [independentCopies, rectangularCoefficients]
  calc
    h = (1 : Matrix (Fin h) (Fin h) ℝ).rank := by simp [Matrix.rank_one]
    _ = (U * V).rank := by rw [hUV]
    _ ≤ U.rank := Matrix.rank_mul_le_left U V
    _ ≤ r := by simpa using Matrix.rank_le_card_width U

private noncomputable def powerBudget (h r : ℕ) : ℕ → ℕ
  | 0 => r
  | k + 1 => amortizedBatchCount h (powerBudget h r k) * r

private noncomputable def batchedPowers {h s p r : ℕ} (hh : 0 < h)
    (D : BatchedCoefficientDecomposition h s p s r) : (k : ℕ) →
    BatchedCoefficientDecomposition h (s ^ (k + 1)) (p ^ (k + 1)) (s ^ (k + 1)) (powerBudget h r k)
  | 0 => by simpa [powerBudget] using D
  | k + 1 => by
    rw [pow_succ s (k + 1), pow_succ p (k + 1)]
    exact batchedCoefficientBlockLift (amortizedBatchCount_capacity h (powerBudget h r k) hh)
      (batchedPowers hh D k) D

/-- The exact affine recurrence works for any real number which is a
lower bound on every positive power's rank root, including outer size one. -/
theorem batch_root_bound {h s p r : ℕ} (hh : 0 < h) (hs : 0 < s) (hp : 0 < p)
    (D : BatchedCoefficientDecomposition h s p s r) (x : ℝ)
    (hx : ∀ k w : ℕ, CoefficientDecomposition
      (rectangularCoefficients (I := Fin (s^(k+1))) (J := Fin (p^(k+1))) (K := Fin (s^(k+1))))
      (Fin w) → x^(k+1) ≤ (w:ℝ)) : (h:ℝ)*x ≤ r := by
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hhr : (h : ℝ) ≤ r := by exact_mod_cast batchCount_le_rank hs hp D
  let g (k : ℕ) : ℝ := powerBudget h r k
  have hstep (k : ℕ) : g (k + 1) ≤ ((r : ℝ) / h) * g k + r := by
    have hceil : (amortizedBatchCount h (powerBudget h r k) : ℝ) ≤ g k / h + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg _) hhR.le)).le
    change (↑(amortizedBatchCount h (powerBudget h r k) * r) : ℝ) ≤ _
    rw [Nat.cast_mul]
    calc
      _ ≤ (g k / h + 1) * (r : ℝ) := mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg _)
      _ = _ := by ring
  have hlow (k : ℕ) : x ^ (k + 1) ≤ g k :=
    hx k _ (restrictCoefficientCopy (⟨0, hh⟩ : Fin h) (batchedPowers hh D k))
  have hinf := amortized_base_le_of_affine_growth ((le_div_iff₀ hhR).mpr (by simpa using hhr))
    (Nat.cast_nonneg r) g (by simp [g, powerBudget]) hstep hlow
  simpa only [mul_comm (h : ℝ)] using (le_div_iff₀ hhR).mp hinf

/-- Each independent rectangular product contributes the full asymptotic
rank exponent to the rank lower bound for the batch. -/
theorem batched_rectangularRankExponent_lowerBound {h s p r : ℕ} (hh : 0 < h) (hs : 1 < s)
    {a : ℝ} (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ p)
    (D : BatchedCoefficientDecomposition h s p s r) :
    (h : ℝ) * (s : ℝ) ^ rectangularRankExponent a ≤ r := by
  have hpN : 0 < p := Nat.cast_pos.mp ((Real.rpow_pos_of_pos (Nat.cast_pos.mpr (zero_lt_one.trans hs) : (0 : ℝ) < s) a).trans_le hp)
  apply batch_root_bound hh (zero_lt_one.trans hs) hpN D
  intro k w E
  have hspow : 1 < s ^ (k + 1) := one_lt_pow₀ hs (Nat.succ_ne_zero k)
  have hpPow : (↑(s ^ (k + 1)) : ℝ) ^ a ≤ (↑(p ^ (k + 1)) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_pow_comm (Nat.cast_nonneg s)]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg s) _) hp _
  have h := rectangularRankExponent_le_realCoefficientBorderRank (r := w)
    hspow ha hpPow (subset_closure (coefficientRankAtMost_of_rectangularDecomposition E))
  simpa only [Nat.cast_pow, ← Real.rpow_pow_comm (Nat.cast_nonneg s)] using h

end MatrixComplexity.PerExampleGradientClipping
