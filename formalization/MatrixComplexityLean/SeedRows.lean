import MatrixComplexityLean.SeedSpan
import MatrixComplexityLean.SeedRead

/-! # The test rows have dimension at most the nonlinear register count -/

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

variable [RCLike F] [CharZero K] {L : Lens F K} {o : Alphabet F}
  {T : Type} [Fintype T] (S : Straight F (XYZ p d q) T m) (E : Extension o L)

theorem graph_pair (x : XY p d q → F) {z : Reg (XYZ p d q) m → K}
    (he : ∀ i, z (.inr i) = 0) :
    dp (S.run L.lift E.ops (up L (graphPoint x))) z =
      dp (up L x) (fun i => z (.inl (.inl i))) +
      dp (up L (prodVal x)) (fun i => z (.inl (.inr i))) := by
  simp [dp,Fintype.sum_sum_type,he,up,graphPoint]

include E in
theorem Straight.rows_bound {x : XY p d q → F} (hd : 0 < d)
    (h : ∀ᶠ z in 𝓝 x, S.res (RingHom.id F) o (graphPoint z) = 0) :
    linearSize (S.R L.lift) ≤ size (Fin m) := by
  have he : ∀ᶠ z in 𝓝 x, S.res L.lift E.ops (up L (graphPoint z)) = 0 := by
    filter_upwards [h] with z hz
    apply L.vec_same
    filter_upwards [E.res S (up L (graphPoint z)),down_up L (graphPoint z),down_zero L T]
      with r hr hu h₀
    rw [hr,hu,hz,h₀]
  let A := adj (S.R L.lift)
  have hm : linearSize (dropTo A Sum.inr) ≤ size (Fin m) := by
    simpa [linearSize,size] using (LinearMap.range (dropTo A Sum.inr)).finrank_le
  apply le_trans (adj_rank_bound _)
  apply le_trans _ hm
  apply size_ker
  intro v hv
  have hx : ∀ i, A v (.inr i) = 0 := fun i => congrFun hv i
  let a := fun i => A v (.inl (.inl i))
  let b := fun i => A v (.inl (.inr i))
  have hu : ∀ᶠ z in 𝓝 x, dp (up L z) a + dp (up L (prodVal z)) b =
      dp (S.run L.lift E.ops (up L (graphPoint x))) (A v) := by
    filter_upwards [he] with z hz
    unfold a b
    rw [← graph_pair S E z hx,← sub_eq_zero,← dp_sub]
    change dp _ (adj _ v) = _
    rw [← adj_spec,S.sub_rows]
    change dp (S.res L.lift E.ops (up L (graphPoint z)) - S.res L.lift E.ops (up L (graphPoint x))) v = _
    rw [hz,he.self_of_nhds,sub_zero,nil_dp]
  obtain ⟨ha,hb⟩ := graph_full L hd hu
  funext i
  rcases i with (i|j)|k
  · exact congrFun ha i
  · exact congrFun hb j
  · exact hx k

end MatrixComplexity.LimitedRandomness
