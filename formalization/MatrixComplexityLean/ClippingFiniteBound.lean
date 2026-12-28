import MatrixComplexityLean.ClippingHardRank
import MatrixComplexityLean.RectangularRankBase

/-! # Exact finite lower bounds, including a one-dimensional outer axis -/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping

open DeltaRule BilinearAlgorithms MatrixProductVerification Set

/-- Tensor powers of a matrix product are products on tuples of indices.
Here each tuple axis is reindexed by the finite set of the same cardinality. -/
def powerRoots (n L : ℕ) : Set ℝ :=
  {x | ∃ k r : ℕ, Nonempty (CoefficientDecomposition
      (rectangularCoefficients (I := Fin (n^(k+1))) (J := Fin (L^(k+1)))
        (K := Fin (n^(k+1)))) (Fin r)) ∧ x = (r:ℝ)^(((k+1:ℕ):ℝ)⁻¹)}

def asymptoticRank (n L : ℕ) := sInf (powerRoots n L)
def batchRank (m n L : ℕ) := sInf {r | CoefficientRankAtMost (batchProductCoefficients m n L n) r}

variable {m T d n L s r : ℕ}

theorem roots_nonempty (n L : ℕ) : (powerRoots n L).Nonempty := by
  exact ⟨_,0,_,⟨entrywiseRectangularCoefficients _ _ _⟩,rfl⟩

theorem asymptoticRank_le (k : ℕ) (D : CoefficientDecomposition
    (rectangularCoefficients (I := Fin (n^(k+1))) (J := Fin (L^(k+1))) (K := Fin (n^(k+1)))) (Fin r)) :
    (asymptoticRank n L)^(k+1) ≤ (r:ℝ) := by
  have hb : ∀ x ∈ powerRoots n L, 0 ≤ x := by
    rintro _ ⟨_,w,_,rfl⟩
    exact Real.rpow_nonneg (Nat.cast_nonneg w) _
  have hx : asymptoticRank n L ≤ (r:ℝ)^(((k+1:ℕ):ℝ)⁻¹) :=
    csInf_le ⟨0,hb⟩ (show _ ∈ powerRoots n L from ⟨k,r,⟨D⟩,rfl⟩)
  exact (pow_le_pow_left₀ (le_csInf (roots_nonempty _ _) hb) hx _).trans_eq
    (Real.rpow_inv_natCast_pow (Nat.cast_nonneg r) (Nat.succ_ne_zero k))

theorem batch_asymptotic (hm : 0 < m) (hn : 0 < n) (hL : 0 < L)
    (h : CoefficientRankAtMost (batchProductCoefficients m n L n) r) :
    (m:ℝ) * asymptoticRank n L ≤ batchRank m n L ∧ batchRank m n L ≤ r := by
  have ha : CoefficientRankAtMost (batchProductCoefficients m n L n) (batchRank m n L) :=
    csInf_mem (s := {q | CoefficientRankAtMost (batchProductCoefficients m n L n) q}) ⟨r,h⟩
  obtain ⟨D⟩ := batchedDecomposition_of_coefficientRankAtMost ha
  exact ⟨batch_root_bound hm hn hL D _ (fun k _ => asymptoticRank_le k),
    csInf_le (OrderBot.bddBelow _) h⟩

theorem aspect_le_asymptoticRank (hn : 1 < n) {a : ℝ} (ha : 0 ≤ a) (hL : (n:ℝ)^a ≤ L) :
    (n:ℝ)^rectangularRankExponent a ≤ asymptoticRank n L := by
  apply le_csInf (roots_nonempty n L)
  rintro _ ⟨k,r,⟨D⟩,rfl⟩
  have hp : ((n^(k+1):ℕ):ℝ)^a ≤ ((L^(k+1):ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_pow,← Real.rpow_pow_comm (Nat.cast_nonneg n)]
    exact pow_le_pow_left₀ (by positivity) hL _
  have hc := rectangularRankExponent_le_realCoefficientBorderRank
    (one_lt_pow₀ hn (Nat.succ_ne_zero k)) ha hp
    (subset_closure (coefficientRankAtMost_of_rectangularDecomposition D))
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero k) (by positivity)
  rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg r) (Nat.succ_ne_zero k)]
  simpa only [Nat.cast_pow,← Real.rpow_pow_comm (Nat.cast_nonneg n)] using hc

/-- Theorem 4.6 with c = 1/44. No assumption on the exponent profile
enters this result. The tree need only work on the strictly active family. -/
theorem finite_entry_bound [NeZero d] (hm : 1 ≤ m) (ht : 4 ≤ T) (hd : 4 ≤ d)
    (h : Solves (active m T d) (first m T d) s) :
    (m:ℝ) * asymptoticRank (min T d/4) (max T d/4) ≤ batchRank m (min T d/4) (max T d/4) ∧
      batchRank m (min T d/4) (max T d/4) ≤ 44*s :=
  batch_asymptotic hm (by omega) (by omega) (Marked.direct_sum h hm ht hd)

end MatrixComplexity.PerExampleGradientClipping
