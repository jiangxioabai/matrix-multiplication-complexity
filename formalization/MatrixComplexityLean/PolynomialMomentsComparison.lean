import MatrixComplexityLean.AttentionToMoments
import MatrixComplexityLean.MomentsToAttention
import MatrixComplexityLean.PolynomialAttentionEvaluation

/-! # Theorem C.1 including the equality case of the width threshold -/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention.Multipoint

open CircuitWork Set

variable {N d r H : ℕ} {a : ℝ}

theorem moments_comparison (hr : Even r) (hr' : 2 ≤ r) (H : ℕ) :
    ∃ b : ℕ, ∀ N d : ℕ, 2 ≤ N → 1 ≤ d →
      E N d r ≤ b*T N d r ∧ T N d r ≤ b*E N d r ∧ C N d r ≤ b*T N d r ∧
      (d^(r-1) ≤ H*N → T N d r ≤ b*C N d r ∧
        ∀ s : ℕ, ∀ U : Set (Data (Inputs N d)), IsOpen U → U.Nonempty →
          EAC U (attention N d r) s → T N d r ≤ b*s) := by
  have h₁ : 1 ≤ r := by omega
  obtain ⟨b,hb⟩ := local_moments hr h₁ H
  let c := 6 + 2*transposeFactor r + b
  refine ⟨c,?_⟩
  intro N d hN hd
  have ht : transposeFactor r ≤ c := by unfold c; omega
  have hc : b ≤ c := by unfold c; omega
  obtain ⟨he,hm⟩ := transpositions hN hd h₁
  refine ⟨he.trans (Nat.mul_le_mul_right _ ht),hm.trans (Nat.mul_le_mul_right _ ht),
    (attention_of_moments hN hd hr h₁).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),?_⟩
  intro h
  letI : NeZero N := ⟨by omega⟩
  exact ⟨(hb hN hd h isOpen_univ univ_nonempty (C_attained hr d)).trans (Nat.mul_le_mul_right _ hc),
    fun _ _ ho hu ha => (hb hN hd h ho hu ha).trans (Nat.mul_le_mul_right _ hc)⟩

theorem moments_boundary (hN : 1 ≤ N) (hr : 2 ≤ r) (ha : 0 ≤ a)
    (hu : a ≤ 1/((r:ℝ)-1)) :
    (width a N)^(r-1) ≤ 2^(r-1)*N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hc : (width a N : ℝ) ≤ 2 * (N:ℝ)^a := by
    unfold width
    linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg N) a),
      Real.one_le_rpow hn ha]
  have hr' : (1:ℝ) < r := by exact_mod_cast hr
  have hs : a*((r-1:ℕ):ℝ) ≤ 1 := by
    rw [Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]
    exact (le_div_iff₀ (by linarith : (0:ℝ)<r-1)).mp hu
  have hk := pow_le_pow_left₀ (Nat.cast_nonneg _) hc (r-1)
  have hq : ((N:ℝ)^a)^(r-1) = (N:ℝ)^(a*((r-1:ℕ):ℝ)) := by
    rw [Real.rpow_mul (Nat.cast_nonneg N),Real.rpow_natCast]
  rw [mul_pow,hq] at hk
  have h := Real.rpow_le_rpow_of_exponent_le hn hs
  rw [Real.rpow_one] at h
  exact_mod_cast hk.trans (mul_le_mul_of_nonneg_left h (by positivity))

end MatrixComplexity.ExactPolynomialAttention.Multipoint
