import MatrixComplexityLean.TrafficSquare

/-! # Uniform independent-product inequality, down to width three -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

open Real

theorem product_shape {C : ℝ} (spec : SpectralPlacement)
    (hd : 4 ≤ d) (hd' : d ≤ n) (hm : 0 < M)
    (hc : 0 < C) (hb : (M:ℝ) ≤ C*(n:ℝ)*d)
    (h : ComputesIO (attention n d M) T) :
    n * (d:ℝ)^((5:ℝ)/4) / (M:ℝ)^((1:ℝ)/8) ≤ 2 * squareFactor C * T := by
  haveI : NeZero n := ⟨by omega⟩
  have h0 : 0 < d := by omega
  have hi : (n:ℝ)*d ≤ T := by
    have he := attention_reads (by omega) h
    exact_mod_cast (show n*d ≤ T by nlinarith)
  have hm' : (M:ℝ) ≤ C*T := hb.trans (by rw [mul_assoc];gcongr)
  obtain ⟨p,hp,hr⟩ := independent_cover (G:=n/d) (s:=d/4) hm
    ((Nat.mul_le_mul_left _ (show 4*(d/4) ≤ d by omega)).trans (Nat.div_mul_le_self _ _))
    (by omega) h
  have ht := square_tripod spec hr (by omega) (by positivity)
  have hm0 : 0 < (M:ℝ) := by exact_mod_cast hm
  have hd0 : 0 < (d:ℝ) := by positivity
  have hg : n ≤ 2 * (n/d) * d := by
    have hs := Nat.div_pos hd' h0
    nlinarith [Nat.mod_add_div n d,Nat.mod_lt n h0,Nat.mul_le_mul_left d hs]
  have hk : (n:ℝ) ≤ 2 * ((n/d:ℕ):ℝ) * d := by exact_mod_cast hg
  have hb' : (p:ℝ)*M ≤ (1+C)*T := by
    have hc : (p:ℝ)*M ≤ T+(M:ℝ) := by exact_mod_cast hp
    linarith
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (2*((n/d:ℕ):ℝ)*d)*(d:ℝ)^((5:ℝ)/4) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = 2*((n/d:ℕ):ℝ) * (d:ℝ)^((9:ℝ)/4) := by
      rw [show (9:ℝ)/4 = 1+5/4 by norm_num,rpow_add hd0,rpow_one,mul_assoc]
    _ ≤ 2*((n/d:ℕ):ℝ) * (8*((d/4:ℕ):ℝ))^((9:ℝ)/4) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
        (by exact_mod_cast (show d ≤ 8*(d/4) by omega)) (by norm_num)) (by positivity)
    _ = 2*(8:ℝ)^((9:ℝ)/4) * (((n/d:ℕ):ℝ)*((d/4:ℕ):ℝ)^((9:ℝ)/4)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
    _ ≤ 2*(8:ℝ)^((9:ℝ)/4) * (p * ((4*M:ℕ):ℝ)^((9:ℝ)/8)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = 2*(8:ℝ)^((9:ℝ)/4) * 4^((9:ℝ)/8) * ((p:ℝ)*M) * (M:ℝ)^((1:ℝ)/8) := by
      rw [Nat.cast_mul,Real.mul_rpow (by positivity) hm0.le,
        show (M:ℝ)^((9:ℝ)/8) = M * (M:ℝ)^((1:ℝ)/8) by
          rw [show (9:ℝ)/8=1+1/8 by norm_num,rpow_add hm0,rpow_one]]
      push_cast
      ring
    _ ≤ _ := by
      have he := mul_le_mul_of_nonneg_left hb'
        (show 0 ≤ 2*(8:ℝ)^((9:ℝ)/4) * 4^((9:ℝ)/8) by positivity)
      unfold squareFactor
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact he.trans_eq (by ring)

theorem independent_finite {C : ℝ} (spec : SpectralPlacement)
    (hd : 3 ≤ d) (hd' : d ≤ n) (hm : 0 < M)
    (hc : 0 < C) (hb : (M:ℝ) ≤ C*(n:ℝ)*d)
    (h : ComputesIO (attention n d M) T) :
    n * (d:ℝ)^((5:ℝ)/4) / (M:ℝ)^((1:ℝ)/8) ≤ (3 + 2*squareFactor C)*T := by
  have hpos := squareFactor_pos hc
  by_cases ht : 4 ≤ d
  · exact (product_shape spec ht hd' hm hc hb h).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hi := attention_reads (by omega) h
  have hd0 : d = 3 := by omega
  have hi' : (n:ℝ) * d^2 ≤ 3*(T:ℝ) := by
    exact_mod_cast (show n*d^2 ≤ 3*T by subst d;norm_num;nlinarith)
  exact (div_le_self (by positivity) (one_le_rpow (Nat.one_le_cast.mpr hm) (by norm_num))).trans
    ((mul_le_mul_of_nonneg_left (show (d:ℝ)^((5:ℝ)/4) ≤ (d:ℝ)^2 by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by norm_num))
        (by positivity)).trans (hi'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))))

end MatrixComplexity.Communication
