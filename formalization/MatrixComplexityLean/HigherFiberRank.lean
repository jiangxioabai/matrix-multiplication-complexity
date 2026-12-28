import MatrixComplexityLean.HigherPivot

/-! # Bounding a matrix sum by the number of distinct left or right factors -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


namespace Flatten

open Matrix
variable {u v c : ℕ} [Fintype I] [Fintype J]

theorem charge_left (ρ : I → J) {A : I → Block u c} {B : I → Block c v}
    (h : Function.FactorsThrough A ρ) :
    (∑ i, A i * B i).rank ≤ Fintype.card J * c := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ ρ]
  apply (rank_sum _ _ (c:=c) ?_).trans (by simp)
  intro j
  let M := Function.extend ρ A 0 j
  have he : (∑ i ∈ Finset.univ.filter (fun i => ρ i = j), A i * B i) =
      M * ∑ i ∈ Finset.univ.filter (fun i => ρ i = j), B i := by
    rw [Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    unfold M
    rw [← (Finset.mem_filter.mp hi).2,h.extend_apply]
  rw [he]
  exact (rank_mul_le_left _ _).trans (rank_le_width _)

theorem charge_right (ρ : I → J) {A : I → Block u c} {B : I → Block c v}
    (h : Function.FactorsThrough B ρ) :
    (∑ i, A i * B i).rank ≤ Fintype.card J * c := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ ρ]
  apply (rank_sum _ _ (c:=c) ?_).trans (by simp)
  intro j
  let M := Function.extend ρ B 0 j
  have he : (∑ i ∈ Finset.univ.filter (fun i => ρ i = j), A i * B i) =
      (∑ i ∈ Finset.univ.filter (fun i => ρ i = j), A i) * M := by
    rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    unfold M
    rw [← (Finset.mem_filter.mp hi).2,h.extend_apply]
  rw [he]
  exact (rank_mul_le_right _ _).trans (rank_le_height _)

theorem rank_combine {A B : Block u v} {x y : ℕ} (h : A.rank ≤ x) (g : B.rank ≤ y) :
    (A+B).rank ≤ x+y := (rank_add _ _).trans (Nat.add_le_add h g)

end Flatten

end MatrixComplexity.TensorAttention
