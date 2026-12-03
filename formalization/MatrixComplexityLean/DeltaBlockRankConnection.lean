import MatrixComplexityLean.AlgebraicBorderRank
import MatrixComplexityLean.DeltaAmortizedRank
import MatrixComplexityLean.DeltaBilinearReduction
import MatrixComplexityLean.DeltaBlockBatching
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-!
# The coefficient rank of the delta-rule product batch

Evaluate a shared product algorithm on matrix units to obtain the coefficients
used by the block lift. The resulting geometric budget bounds the mixed
readout rank whenever a single-product tensor-power lower bound is available.

At OpenAI Math revision `3344da59991ed94f9ba711217b29c1d760badfa6`, the optional
upstream import `OAI.LinearAlgebra.MatrixMultiplication.Rectangular.ASI`
exports `OAI.MatrixMultiplication.Arithmetic.equalRectangular_inequality`.
It bounds `h * s ^ rectangularOmega ℝ k` by the rank of a direct sum of `h`
copies of shape `(s,p,s)` when `2 ≤ s`, `0 ≤ k`, and `s^k ≤ p`. To identify
the coefficient tensors, reverse the two coordinates in the output factor.
The upstream tensor uses `(column,row)` instead of `(row,column)`.
-/

namespace MatrixComplexity.DeltaRule

open scoped BigOperators
open MatrixComplexity.BilinearAlgorithms

variable {h s p r : ℕ}

private noncomputable def leftUnit (x : Fin h × (Fin s × Fin p)) : QueryBatch h s p :=
  fun u => if u = x.1 then matrixUnit x.2.1 x.2.2 else 0

private noncomputable def rightUnit (y : Fin h × (Fin p × Fin s)) : AuxBatch h s p :=
  fun u => if u = y.1 then matrixUnit y.2.1 y.2.2 else 0

private theorem mul_units_entry {a b c : ℕ} (x : Fin a × Fin b) (y : Fin b × Fin c)
    (z : Fin a × Fin c) :
    ((matrixUnit x.1 x.2 : Mat a b ℝ) * (matrixUnit y.1 y.2 : Mat b c ℝ) : Mat a c ℝ) z.1 z.2 =
      rectangularCoefficients x y z := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x.2]
  · by_cases hi : x.1 = z.1 <;> by_cases hk : x.2 = y.1 <;> by_cases hj : y.2 = z.2 <;>
      simp_all [rectangularCoefficients, eq_comm]
  · intro j _ hj
    simp [hj]
  · simp

private theorem batchProducts_unit_entry (x : Fin h × (Fin s × Fin p))
    (y : Fin h × (Fin p × Fin s)) (z : Fin h × (Fin s × Fin s)) :
    batchProducts (leftUnit x) (rightUnit y) z.1 z.2.1 z.2.2 =
      independentCopies rectangularCoefficients x y z := by
  by_cases hx : z.1 = x.1
  · by_cases hy : z.1 = y.1
    · have hxy : x.1 = y.1 := hx.symm.trans hy
      simp [batchProducts, leftUnit, rightUnit, independentCopies, hx, hxy, mul_units_entry]
    · have hn : x.1 ≠ y.1 := fun he => hy (hx.trans he)
      simp [batchProducts, leftUnit, rightUnit, independentCopies, hx, hn]
  · have hn : x.1 ≠ z.1 := Ne.symm hx
    simp [batchProducts, leftUnit, independentCopies, hx, hn]

/-- The product algorithm gives a coefficient decomposition with the same terms. -/
noncomputable def batchedCoefficientDecomposition_of_sharedProducts
    (D : SharedProducts r (batchProducts (h := h) (s := s) (p := p))) :
    BatchedCoefficientDecomposition h s p s r where
  left t x := D.left t (leftUnit x)
  right t y := D.right t (rightUnit y)
  output t z := D.out t z.1 z.2.1 z.2.2
  computes := by
    intro x y z
    rw [← batchProducts_unit_entry, D.computes]
    simp [Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]

/-- Translate an indexed rectangular coefficient decomposition to the shared
exact-rank predicate for the matrix product pairing. -/
theorem coefficientRankAtMost_of_rectangularDecomposition {a b c r : ℕ}
    (D : CoefficientDecomposition
      (rectangularCoefficients (I := Fin a) (J := Fin b) (K := Fin c)) (Fin r)) :
    CoefficientRankAtMost (coefficientTensor
      (matrixProductPairing (K := ℝ) (m := a) (n := b) (p := c))) r := by
  refine ⟨Fin r, Finset.univ, D.left, D.right, D.output, by simp, ?_⟩
  rintro ⟨x, y, z⟩
  change matrixProductPairing (matrixUnit (K := ℝ) x.1 x.2) (matrixUnit y.1 y.2)
    (matrixUnit z.1 z.2) = ∑ t, D.left t x * D.right t y * D.output t z
  rw [matrixProductPairing_matrixUnit]
  exact D.computes x y z

/-- The ceiling batch count has enough lanes for every outer rank term. -/
theorem amortizedBatchCount_capacity (h r : ℕ) (hh : 0 < h) : r ≤ amortizedBatchCount h r * h := by
  have hhreal : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hcast : (r : ℝ) ≤ (amortizedBatchCount h r : ℝ) * (h : ℝ) :=
    (div_le_iff₀ hhreal).mp (Nat.le_ceil ((r : ℝ) / h))
  exact_mod_cast hcast

/-- From the finite normalized readout reduction and verified block lift, the
amortized lower bound follows from the single-product tensor-power lower bound. -/
theorem mixedReadout_amortizedLowerBound_of_powerBounds
    (β η : ℝ) (hα : β * η ^ 2 ≠ 0) (hlambda : 1 - β * η ^ 2 ≠ 0) (hh : 0 < h)
    (D : SharedProducts r (finiteMixedReadouts (h := h) (s := s) (p := p) β η)) (base : ℝ)
    (hlower : ∀ k n : ℕ, CoefficientRankAtMost (coefficientTensor
      (matrixProductPairing (K := ℝ) (m := s ^ (k + 1)) (n := p ^ (k + 1))
        (p := s ^ (k + 1)))) n → base ^ (k + 1) ≤ (n : ℝ)) : (h : ℝ) * (base - 1) ≤ r := by
  let q := amortizedBatchCount h r
  let C := batchedCoefficientDecomposition_of_sharedProducts
    (sharedProducts_batchProducts_of_readouts β η hα hlambda D)
  let g (k : ℕ) : ℝ := (r : ℝ) * (q : ℝ) ^ k
  refine amortized_rank_lowerBound_of_recurrence h r hh base g (by simp [g]) ?_ ?_
  · intro k
    dsimp [g]
    change (r : ℝ) * (q : ℝ) ^ (k + 1) ≤ (q : ℝ) * ((r : ℝ) * (q : ℝ) ^ k)
    rw [pow_succ']
    exact le_of_eq (by ring)
  · intro k
    have hd := singleCoefficientPowers (⟨0, hh⟩ : Fin h) (amortizedBatchCount_capacity h r hh) C k
    simpa only [g, q, Nat.cast_mul, Nat.cast_pow] using
      hlower k (r * q ^ k) (coefficientRankAtMost_of_rectangularDecomposition hd)

end MatrixComplexity.DeltaRule
