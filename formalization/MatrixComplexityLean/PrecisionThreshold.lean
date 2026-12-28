import MatrixComplexityLean.PrecisionEstimates
import MatrixComplexityLean.PrecisionCapture

/-! # The stated double-exponential accuracy covers the grid and the error bound -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


open Hessian Oscillation

def size (n : ℕ) := 1000*(n+2)^5
def threshold (n : ℕ) : ℝ := 1 / (2:ℝ)^(2^((size n)^6))

namespace Mixed
variable {M A : ℕ}

theorem grid_width_bound (hm : 128 ≤ M) (hc : k ≤ M) (hs : s ≤ M) :
    width k s + 2 ≤ 2^(2^(M^5)) := by
  let e := 100*(100*s+77+2)^2
  have hk : k ≤ 2^M := hc.trans Nat.lt_two_pow_self.le
  have hC : 1 ≤ 2^e := Nat.one_le_pow _ _ (by decide)
  have he : M+3+e ≤ M^5 := by
    have he' : e ≤ 100*(101*M)^2 := Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (by omega) _)
    have h1 := Nat.mul_le_mul_right (M^2) hm
    have h2 := Nat.mul_le_mul_right (M^3) hm
    have h3 := Nat.mul_le_mul_right (M^4) hm
    nlinarith
  change k*(3*(2^e+1))+2 ≤ _
  calc
    _ ≤ 2^M*(8*2^e) := by
      have hh : 1 ≤ 2^M := Nat.one_le_pow _ _ (by decide)
      nlinarith [Nat.mul_le_mul_right (2^e) hk]
    _ = 2^(M+3+e) := by rw [pow_add,pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (he.trans Nat.lt_two_pow_self.le)

theorem room (hm : 128 ≤ M) : 32*M ≤ 2^(2^(M^5)) := by
  have h1 : 32*M ≤ M^5 := (show 32*M ≤ M^2 by nlinarith).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  exact h1.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)

theorem margin (hm : 128 ≤ M) :
    (2^(2^(M^5)) : ℕ)^16 ≤ 2^(2^(M^6)) := by
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [show 16 = 2^4 from rfl,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h1 := Nat.mul_le_mul_right (M^5) hm
  have h2 : M ≤ M^5 := Nat.le_self_pow (by decide) _
  nlinarith


theorem coverage (hh : h ≤ m) (hs : s ≤ (m+1)*m*h) :
    let M := size (m+1)
    128 ≤ M ∧ m+1 ≤ M ∧ (m+1)*m ≤ M ∧ Fintype.card (Zone m h) ≤ M ∧
      8*(s+m)+1 ≤ M ∧ s+m + reference (m+1) (h+1)+1 ≤ M := by
  have h1 : s ≤ (m+1)*m*m := hs.trans (Nat.mul_le_mul_left _ hh)
  have h2 : (m+1)*h*(m*h) ≤ (m+1)*m*(m*m) := by gcongr
  have h3 : (m+1)*(m+1)*((h+1)*2) ≤ (m+1)*(m+1)*((m+1)*2) := by gcongr
  simp only [Zone,Block,Rows,Fintype.card_prod,Fintype.card_fin,reference,size]
  have h4 := Nat.zero_le (m^4)
  have h5 := Nat.zero_le (m^5)
  have h6 := Nat.zero_le (m^3)
  have h7 := Nat.zero_le (m^2)
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem step_estimate {a b R : ℝ} (hr : 2 ≤ R) (ha : 2*a ≤ R)
    (hb : 32*b ≤ R) (hb0 : 0 ≤ b) (he : ε ≤ 1/R^16)
    {w : ℝ} (hw : w ≤ R) (hw0 : 0 ≤ w) :
    w*(1/R^4) ≤ 1/2 ∧ a*(w*(1/R^4)) ≤ 1/R/2 ∧
      16*(b*ε)/(1/R^4)^2 ≤ 1/R/2 := by
  have hp : 0 < R := by linarith
  have h1 : 1 ≤ R := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
    have h := pow_le_pow_right₀ h1 (by decide : 2 ≤ 4)
    nlinarith
  · have h : a*w ≤ R*R/2 := by nlinarith
    have h' : R^2 ≤ R^3 := pow_le_pow_right₀ h1 (by decide)
    field_simp
    nlinarith
  · calc
      _ ≤ 16*(b*(1/R^16))/(1/R^4)^2 := by gcongr
      _ ≤ _ := by
        have h' : R ≤ R^7 := by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 7)
        field_simp
        linarith

end Mixed

end MatrixComplexity.AttentionPrecision
