import MatrixComplexityLean.PrecisionHeight

/-! # Restriction of an integer test to the block-diagonal subspace -/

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

open MvPolynomial
variable (S : Finset (Block n m h →₀ ℕ)) (z : S → ℤ)

def pull : MvPolynomial (Rows n m) ℂ :=
  ∑ u : S, C (z u : ℂ) * feature u.val (embed (fun i => MvPolynomial.X i))

theorem pull_eval (B : Rows n m → ℂ) : eval B (pull S z) = test S z (embed B) := by
  simp [pull,test,feature,embed,apply_ite (eval B)]

theorem pull_degree (hc : Fintype.card (Block n m h) ≤ M)
    (hu : ∀ i : S, ∀ j, i.val j ≤ D) : (pull S z).totalDegree ≤ M*D := by
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _ : Block n m h, D := by
      refine Finset.sum_le_sum fun j _ => (totalDegree_pow _ _).trans ?_
      have he : (embed (h:=h) (fun i => (MvPolynomial.X i : MvPolynomial (Rows n m) ℂ)) j).totalDegree
          ≤ 1 := by unfold embed; split <;> simp
      exact (Nat.mul_le_mul (hu i j) he).trans (by simp)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right D hc

end Hessian

end MatrixComplexity.AttentionPrecision
