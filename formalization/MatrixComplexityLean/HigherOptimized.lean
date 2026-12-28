import MatrixComplexityLean.HigherCutoff
import MatrixComplexityLean.HigherImprovement

/-! # The optimized attention exponent and the extended cubic interval -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open DeltaRule AsymptoticCosts Real
variable {a b c e r x y z : ℝ}

variable {κ : ℝ}

theorem theorem_4_5 (modes : GradedModes) (hr : PartitionLaw κ) (H : Hypothesis21)
    (ha : 0 < a) (hu : a ≤ 1) (h : Split a e) :
    NatUpper (fun n => size .tensor n (side a n)) (beta a e) ∧
    (2/3 < a → beta a e < gamma a) ∧ (beta a e = 3 ↔ a ≤ ac) := by
  refine ⟨?_,fun ht => h.improvement H ht hu,h.cubic_iff ha⟩
  rw [← bill_exact H ha hu h.1.le (h.small ha hu).le]
  exact theorem_4_4 modes hr ha hu h.1 (by linarith [h.2.1])

theorem tensor_linear (modes : GradedModes) (hr : PartitionLaw κ) (H : Hypothesis21) :
    NatUpper (fun n => size .tensor n n) (3101038611/1000000000) := by
  obtain ⟨e,he,_⟩ := split_unique (a:=1) zero_lt_one
  simpa using (theorem_4_5 modes hr H zero_lt_one le_rfl he).1.weaken (linear_certificate he).le

theorem tensor_cubic (modes : GradedModes) (hr : PartitionLaw κ)
    (H : Hypothesis21) (ha : 0 < a) (hu : a ≤ ac) :
    PowerGrowth (fun n => (size .tensor n (side a n):ℝ)) 3 := by
  obtain ⟨e,he,_⟩ := split_unique ha
  have ht := (theorem_4_5 modes hr H ha (by linarith [cubic_enclosure.2]) he).1
  rw [(he.cubic_iff ha).mpr hu] at ht
  refine ⟨ht, lowerBound_of_scaled_bound (show (0:ℝ) < 2 by norm_num) ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  haveI : NeZero n := ⟨by omega⟩
  haveI : NeZero (side a n) := ⟨(side_pos _ (by omega : 0 < n)).ne'⟩
  have hh := (cubic n (side a n)).1
  have hw : 2*n ≤ n^3 := by nlinarith [Nat.mul_le_mul_right n (show 2 ≤ n^2 by nlinarith)]
  rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact_mod_cast (show n^3 ≤ 2 * size .tensor n (side a n) by omega)

end MatrixComplexity.TensorAttention
