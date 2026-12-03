import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Tensor features for polynomial kernels

This self-contained finite-algebra module expands dot-product powers into
tensor-power features and factors weighted polynomial-attention numerators.
-/

noncomputable section

namespace MatrixComplexity
namespace PolynomialKernelFeatures

def dotProduct {n : Nat} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

/-- The degree-`d` tensor feature indexed by a length-`d` tuple of coordinates. -/
def tensorPowerFeature {n d : Nat} (x : Fin n → ℝ)
    (indices : Fin d → Fin n) : ℝ :=
  ∏ r : Fin d, x (indices r)

/-- Every power of the dot-product kernel has an exact tensor-power feature map. -/
theorem polynomial_kernel_feature_identity {n d : Nat}
    (x y : Fin n → ℝ) :
    dotProduct x y ^ d =
      ∑ indices : Fin d → Fin n,
        tensorPowerFeature x indices * tensorPowerFeature y indices := by
  classical
  unfold dotProduct tensorPowerFeature
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro indices hi
  rw [Finset.prod_mul_distrib]

/-- A batch-weighted degree-`d` polynomial-kernel numerator contracts the
query's degree-`d` features with the corresponding weighted key-feature sum. -/
theorem polynomial_attention_feature_factorization {n N d : Nat}
    (q : Fin n → ℝ) (keys : Fin N → Fin n → ℝ) (weights : Fin N → ℝ) :
    (∑ t : Fin N, dotProduct q (keys t) ^ d * weights t) =
      ∑ indices : Fin d → Fin n,
        tensorPowerFeature q indices *
          (∑ t : Fin N, tensorPowerFeature (keys t) indices * weights t) := by
  classical
  calc
    ∑ t : Fin N, dotProduct q (keys t) ^ d * weights t =
        ∑ t : Fin N, ∑ indices : Fin d → Fin n,
          tensorPowerFeature q indices * tensorPowerFeature (keys t) indices *
            weights t := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [polynomial_kernel_feature_identity, Finset.sum_mul]
    _ = ∑ indices : Fin d → Fin n, ∑ t : Fin N,
          tensorPowerFeature q indices * tensorPowerFeature (keys t) indices *
            weights t := by
      calc
        ∑ t : Fin N, ∑ indices : Fin d → Fin n,
            tensorPowerFeature q indices * tensorPowerFeature (keys t) indices *
              weights t =
            ∑ p : Fin N × (Fin d → Fin n),
              tensorPowerFeature q p.2 * tensorPowerFeature (keys p.1) p.2 *
                weights p.1 :=
          (Fintype.sum_prod_type' (fun t indices =>
            tensorPowerFeature q indices * tensorPowerFeature (keys t) indices *
              weights t)).symm
        _ = ∑ p : (Fin d → Fin n) × Fin N,
            tensorPowerFeature q p.1 * tensorPowerFeature (keys p.2) p.1 *
              weights p.2 := by
          refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ ?_
          intro p
          rfl
        _ = ∑ indices : Fin d → Fin n, ∑ t : Fin N,
            tensorPowerFeature q indices * tensorPowerFeature (keys t) indices *
              weights t :=
          Fintype.sum_prod_type' (fun indices t =>
            tensorPowerFeature q indices * tensorPowerFeature (keys t) indices *
              weights t)
    _ = ∑ indices : Fin d → Fin n,
          tensorPowerFeature q indices *
            (∑ t : Fin N, tensorPowerFeature (keys t) indices * weights t) := by
      apply Finset.sum_congr rfl
      intro indices hindices
      calc
        ∑ t : Fin N, tensorPowerFeature q indices *
            tensorPowerFeature (keys t) indices * weights t =
            ∑ t : Fin N, tensorPowerFeature q indices *
              (tensorPowerFeature (keys t) indices * weights t) := by
          apply Finset.sum_congr rfl
          intro t ht
          ring
        _ = tensorPowerFeature q indices *
            (∑ t : Fin N, tensorPowerFeature (keys t) indices * weights t) := by
          rw [Finset.mul_sum]

end PolynomialKernelFeatures
end MatrixComplexity
