import MatrixComplexityLean.PrecisionBudgets
import MatrixComplexityLean.PrecisionDenominators
import MatrixComplexityLean.PrecisionDistance
import MatrixComplexityLean.PrecisionPullback

/-! # Explicit separation at the double-exponential scale -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}

open RidgePrediction
namespace Hessian

variable {M D A T p : ℕ}

def gap (M : ℕ) : ℝ := 1 / (2:ℝ)^(2^(M^5))
def bill (M D A L : ℕ) :=
  A * (A*2^(M*D*M))^A * M * D * (den M ((8*L^2)^L))^(M*D)

theorem bill_bound {H L : ℕ} (hh : 128 ≤ H) (hm : M ≤ H) (hd : D ≤ H) (ha : A ≤ H)
    (hl : L ≤ H) : bill M D A L ≤ 2^(H^8) := by
  have h1 : 1 ≤ H := by omega
  have ht : H ≤ 2^H := Nat.lt_two_pow_self.le
  have h2 : 2 ≤ 2^H := by omega
  have h8 : 8 ≤ 2^H := by omega
  have h3 : 1 + H*3 ≤ 2^H * 2^H := by nlinarith
  have h4 : (1:ℕ) ≤ 2^H := by omega
  have h5 : 1 ≤ 2^(H*H*H) := Nat.one_le_pow _ _ (by decide)
  unfold bill den
  calc
    _ ≤ H * (H*2^(H*H*H))^H * H * H * ((2*((1+H*3)*(8*H^2)^H)^2)^H)^(H*H) := by
      gcongr <;> change 0 < _ <;> positivity
    _ ≤ 2^H * (2^H * 2^(H*H*H))^H * 2^H * 2^H *
        ((2^H * ((2^H*2^H)*(2^H*(2^H)^2)^H)^2)^H)^(H*H) := by gcongr
    _ ≤ _ := by
      simp only [← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have hh' (i : ℕ) : 128 * H^i ≤ H*H^i := by
        exact Nat.mul_le_mul_right _ hh
      linarith only [hh' 0,hh' 1,hh' 2,hh' 3,hh' 4,hh' 5,hh' 6,hh' 7,
        Nat.zero_le H,Nat.zero_le (H^2),Nat.zero_le (H^3),Nat.zero_le (H^4),
        Nat.zero_le (H^5),Nat.zero_le (H^6),Nat.zero_le (H^7)]

theorem gap_pos (M : ℕ) : 0 < gap M := by unfold gap; positivity

theorem gap_half (M : ℕ) : gap M ≤ 1/2 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact_mod_cast two_le_power (Nat.one_le_pow (M^5) 2 (by decide))

theorem bill_gap {L : ℕ} (hm : 128 ≤ M) (hd : D ≤ 2^(M^4)) (ha : A ≤ 2^(M^4))
    (hl : L ≤ 2^(M^4)) : bill M D A L * gap M < 1 := by
  have h : bill M D A L < 2^(2^(M^5)) := by
    apply (bill_bound (hm.trans (huge hm)) (huge hm) hd ha hl).trans_lt
    apply Nat.pow_lt_pow_right (by decide)
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    rw [show M^5 = M^4*M by ring]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega) _)
  unfold gap
  rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast h

end Hessian

end MatrixComplexity.AttentionPrecision
