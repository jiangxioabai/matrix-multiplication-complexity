import MatrixComplexityLean.TrafficTripod
import MatrixComplexityLean.TrafficReads
import MatrixComplexityLean.TrafficIndependent

/-! # Finite square bounds with explicit constants, including small widths -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

open Real

def squareTerm (n M : ℕ) : ℝ := (n:ℝ)^((9:ℝ)/4) / (M:ℝ)^((1:ℝ)/8)
def squareFactor (C : ℝ) := (8:ℝ)^((9:ℝ)/4) * 4^((9:ℝ)/8) * (1+C)

theorem squareFactor_pos {C : ℝ} (hc : 0 < C) : 0 < squareFactor C := by
  unfold squareFactor
  positivity

theorem quantitative {C : ℝ} (hc : 0 < C) (hs : 0 < s) (hn : n ≤ 8*s) (hm : 0 < M)
    (hh : 0 < h) (hh' : h ≤ 4*M)
    (hm' : (M:ℝ) ≤ C*T) (hp : p*M ≤ T+M)
    (hb : (s:ℝ)^((9:ℝ)/4) ≤ p * (h:ℝ)^((9:ℝ)/8)) :
    squareTerm n M ≤ squareFactor C * T := by
  have hp' : (p:ℝ)*M ≤ (1+C)*T := by
    have h : (p:ℝ)*M ≤ T+(M:ℝ) := by exact_mod_cast hp
    linarith
  have hm0 : 0 < (M:ℝ) := by exact_mod_cast hm
  apply (div_le_iff₀ (by positivity : 0 < (M:ℝ)^((1:ℝ)/8))).mpr
  calc
    _ ≤ (8*(s:ℝ))^((9:ℝ)/4) := rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by norm_num)
    _ = (8:ℝ)^((9:ℝ)/4) * (s:ℝ)^((9:ℝ)/4) := mul_rpow (by norm_num) (by positivity)
    _ ≤ (8:ℝ)^((9:ℝ)/4) * (p * (4*(M:ℝ))^((9:ℝ)/8)) := by
      apply mul_le_mul_of_nonneg_left (hb.trans _) (by positivity)
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
        (by exact_mod_cast hh') (by norm_num)) (by positivity)
    _ = (8:ℝ)^((9:ℝ)/4) * 4^((9:ℝ)/8) * ((p:ℝ)*M) * (M:ℝ)^((1:ℝ)/8) := by
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 4) hm0.le,
        show (M:ℝ)^((9:ℝ)/8) = M * (M:ℝ)^((1:ℝ)/8) by
          rw [show (9:ℝ)/8=1+1/8 by norm_num,rpow_add hm0,rpow_one]]
      ring
    _ ≤ _ := by
      unfold squareFactor
      rw [mul_assoc _ (1+C)]
      gcongr

theorem mm_writes {U : Set (Data (Raw n d n))} (h : ComputesIO (mm n d n M U) T) :
    n*n ≤ T := by simpa [Rows] using h.writes

theorem square_mm_lower {C : ℝ} (spec : SpectralPlacement) {U : Set (Data (Raw n n n))}
    (ho : IsOpen U) (hu : U.Nonempty) (hn : 0 < n) (hm : 0 < M)
    (hc : 0 < C) (hb : (M:ℝ) ≤ C*n^2) (h : ComputesIO (mm n n n M U) T) :
    squareTerm n M ≤ squareFactor C * T := by
  have he : (n:ℝ)^2 ≤ T := by rw [sq];exact_mod_cast mm_writes h
  obtain ⟨p,hp,h⟩ := mm_cover ho hu hm h
  apply quantitative hc hn (by omega) hm (by positivity : 0 < 2*M) (by omega)
    (hb.trans (mul_le_mul_of_nonneg_left he hc.le)) hp
  simpa using square_tripod spec h hn (by positivity)

theorem square_att_lower {C : ℝ} (spec : SpectralPlacement) (hn : 2 ≤ n)
    (hm : 0 < M) (hc : 0 < C) (hb : (M:ℝ) ≤ C*n^2)
    (h : ComputesIO (attention n n M) T) :
    (n:ℝ)^2 + squareTerm n M ≤ (4 + squareFactor C) * T := by
  have he : (n:ℝ)^2 ≤ T := by
    rw [sq]
    have hr := attention_reads hn h
    exact_mod_cast (show n*n ≤ T by nlinarith)
  haveI : NeZero n := ⟨by omega⟩
  have hpos := squareFactor_pos hc
  by_cases h4 : 4 ≤ n
  · obtain ⟨p,hp,hr⟩ := independent_cover (G:=1) (s:=n/4) hm (by omega) (by omega) h
    have hi := quantitative hc (show 0 < n/4 by omega) (show n ≤ 8*(n/4) by omega) hm
      (by positivity : 0 < 4*M) le_rfl (hb.trans (mul_le_mul_of_nonneg_left he hc.le)) hp
      (by simpa using square_tripod spec hr (by omega) (by positivity))
    linarith
  · have hm' : 1 ≤ (M:ℝ) := Nat.one_le_cast.mpr hm
    have ht : squareTerm n M ≤ (n:ℝ) ^ 3 := by
      apply (div_le_self (by positivity) (one_le_rpow hm' (by norm_num))).trans
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by norm_num)
    have hn' : (n:ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
    nlinarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg (n:ℝ))]

end MatrixComplexity.Communication
