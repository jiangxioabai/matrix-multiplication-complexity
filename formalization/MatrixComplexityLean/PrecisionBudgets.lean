import MatrixComplexityLean.PrecisionHeight

/-! # Size budgets for the separator, exponent grid and height estimates -/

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

theorem two_le_power {x : ℕ} (hx : 1 ≤ x) : 2 ≤ 2^x :=
  (show 2 = 2^1 by norm_num).le.trans (Nat.pow_le_pow_right (by decide) hx)

theorem parameters (hm : 128 ≤ M) :
    ∃ D A b L : ℕ, M^M ≤ D ∧ (D+1)^M ≤ A ∧ M*D < b ∧ b^M*b^M ≤ L ∧
      M * (M*D*(2*b^M)) + M * (b^M*(M*D)) ≤ L ∧
      D ≤ 2^(M^4) ∧ A ≤ 2^(M^4) ∧ L ≤ 2^(M^4) := by
  let D := 2^(M^2)
  let b := D^2
  have h0 : 0 < M := by omega
  have h1 : 1 ≤ M := h0
  have h2 : M < D := (Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_right (by decide) (by nlinarith))
  have hb : M*D < b := by unfold b; nlinarith
  have h3 : 1 ≤ b := by omega
  have h4 : b ≤ b^M := Nat.le_self_pow (by omega) _
  have hm' : M ≤ b^M := by nlinarith
  have he' : M*D ≤ b^M := hb.le.trans h4
  have h5 : 3 ≤ b^M := by omega
  have hd : M^M ≤ D := by
    unfold D
    rw [sq,pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have ha : (D+1)^M ≤ b^M := Nat.pow_le_pow_left (by unfold b; nlinarith) _
  have hl : (b^M)^4 ≤ 2^(M^4) := by
    unfold b D
    rw [← pow_mul,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_right (M^3) hm])
  have hh : b^M ≤ (b^M)^4 := Nat.le_self_pow (by decide) _
  refine ⟨D,b^M,b,(b^M)^4,hd,ha,hb,?_,?_,(le_trans (by nlinarith : D ≤ b^M) (hh.trans hl)),hh.trans hl,hl⟩
  · rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  · calc
      _ = 3*M*(M*D)*b^M := by ring
      _ ≤ b^M*b^M*b^M*b^M := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul h5 hm') he')
      _ = _ := by ring

theorem huge (hm : 128 ≤ M) : M ≤ 2^(M^4) :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_self_pow (by decide) _))

end Hessian

end MatrixComplexity.AttentionPrecision
