import MatrixComplexityLean.SeedConcatenate

/-! # Restricting the output of a real trace to a transverse disk -/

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

namespace Slice
open Link
local notation "ι" => RingHom.id ℝ
variable (B : J → I → ℝ) (σ : ℝ →+* K)

def matrix : MapV K J I where
  toFun x i := ∑ j, σ (B j i) * x j
  map_add' := by intro x y; ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by intro a x; ext; simp [Finset.mul_sum,mul_left_comm]

def action (B : J → I → ℝ) (σ : ℝ →+* K) (z : J⊕Empty → K) := matrix B σ (left z)
def pull (B : J → I → ℝ) (σ : ℝ →+* K) (v : I → K) (j : J) :=
  ∑ i, v i * σ (B j i)

theorem paired (v : I → K) (a : J → K) : dp (pull B σ v) a = dp v (matrix B σ a) := by
  simp only [dp,pull,matrix,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_mul,Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]

theorem paired_empty (v : I → K) (a : J⊕Empty → K) :
    dp (Sum.elim (pull B σ v) (0 : Empty → K)) a = dp v (action B σ a) := by
  rw [pair]
  change dp (pull B σ v) (left a) + dp 0 (right a) = _
  rw [nil_dp,add_zero,paired]
  rfl

def Fixed := ∀ j i, Invariant (B j i)

variable {B}
theorem move (h : Fixed B) (δ : Motion K) (x : J → K) :
    δ.vec (matrix B σ x) = matrix B σ (δ.vec x) := by
  ext i
  simp [matrix,Motion.sum,Motion.mul,h _ _ σ δ]

theorem move_pull (h : Fixed B) (δ : Motion K) (x : I → K) :
    δ.vec (pull B σ x) = pull B σ (δ.vec x) := by
  ext j
  simp [pull,Motion.sum,Motion.mul,h _ _ σ δ]

theorem simple (B : J → I → ℝ) (z : J⊕Empty → ℝ) :
    AnalyticAt ℝ (action B ι) z := by
  apply analyticAt_pi_iff.mpr
  exact fun i => Finset.analyticAt_fun_sum _ fun j _ =>
    analyticAt_const.fun_mul (analytic_proj (X:=J⊕Empty) (.inl j) z)

theorem shifted (B : J → I → ℝ) (x y : J⊕Empty → ℝ) (t : ℝ) :
    action B ι (x+t • y) = action B ι x + t • action B ι y := by
  change matrix B ι (left x + t • left y) = _
  rw [map_add,map_smul]
  rfl

end Slice

end MatrixComplexity.LimitedRandomness
