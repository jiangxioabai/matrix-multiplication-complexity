import MatrixComplexityLean.SeedValley

/-! # Critical points on a ball and differentiation of the critical value -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Link

variable {R b c t : ℝ} {x y z g : I → ℝ}

theorem scaled {r : K} {z G : I → K} (h : crit r z G) :
    r • G = dp z G • z := funext h

theorem interior {r : K} {z G : I → K} (h : crit r z G) (hr : r ≠ 0)
    (he : dp z z ≠ r) : G = 0 := by
  have ht := congrArg (dp z) (scaled h)
  rw [dp_scalar,dp_scalar] at ht
  have hu : dp z G = 0 := (mul_eq_zero.mp
    (show dp z G * (dp z z - r)=0 by rw [mul_sub,← ht,mul_comm r,sub_self])).resolve_right
      (sub_ne_zero.mpr he)
  have hm := scaled h
  rw [hu,zero_smul] at hm
  exact (smul_eq_zero.mp hm).resolve_left hr

variable [CharZero K]
theorem tangent {r : K} {z G : I → K} (h : crit r z G) (hr : r ≠ 0)
    {δ : Motion K} (hc : δ r = 0) : dp G (δ.vec z) = 0 := by
  by_cases he : dp z z = r
  · have ht : dp z (δ.vec z) = 0 := by
      have h0 : δ (dp z z) = 0 := he ▸ hc
      rw [δ.dot,dp_comm (δ.vec z),← two_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left two_ne_zero
    apply (mul_eq_zero.mp _).resolve_left hr
    rw [← dp_scale,scaled h,dp_scale,ht,mul_zero]
  · rw [interior h hr he,nil_dp]

theorem half_diff (δ : Motion K) (x : I → K) : δ (halfSquare x) = dp x (δ.vec x) := by
  have ht : δ 2 = 0 := by simpa [one_add_one_eq_two] using δ.add 1 1
  rw [halfSquare,δ.quot _ two_ne_zero ht,δ.dot,dp_comm (δ.vec x)]
  ring

theorem tilt_diff (δ : Motion K) (w : I → K) (y : I⊕J → K) :
    δ (tilt w y) = dp (δ.vec w) (left y) + dp (push w y) (δ.vec y) := by
  rw [tilt,δ.add,δ.dot,half_diff,push_pair,add_assoc]
  rfl

theorem value_diff {δ : Motion K} {r t C : K} {w : I → K} {y G : I⊕J → K}
    (h : crit r y (G - t • push w y)) (hr : r ≠ 0) (hc : δ r = 0)
    (hd : δ C = dp G (δ.vec y)) :
    δ (C - t * tilt w y) = -δ t * tilt w y - t * dp (δ.vec w) (left y) := by
  have he := tangent h hr hc
  rw [dp_sub,dp_scale] at he
  rw [δ.sub,δ.mul,hd,tilt_diff,sub_eq_zero.mp he]
  ring

end Link

end MatrixComplexity.LimitedRandomness
