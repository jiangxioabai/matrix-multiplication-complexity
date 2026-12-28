import MatrixComplexityLean.TopMixedRank
import MatrixComplexityLean.TopSeparateEmbedding

/-! # Free separate preprocessing in the rational model -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


variable {g b r c d : ℕ}

def mixed (P : ArithmeticPath (Batch r c d)) := mixedCount sideOf P.program

/-- Theorem 6.6 in finite size. Any finite separate preprocessing
can be unrolled before the joint gates. Branching and every unilateral
register, including all their preprocessing gates, cost zero here. -/
theorem separate_preprocessing [NeZero c]
    {tree : ArithmeticDecisionTree (Batch r c d) 0}
    (ht : IsRationalDecisionTree tree) (hs : Solves tree univ predict)
    (hr : g*b ≤ r) (hc : g + g*b ≤ c) (hd : b + (b+b) + 2 ≤ d) :
    ∃ P ∈ tree.paths .empty [], ∃ x, P.realized x ∧
      g*b^2 ≤ comparisons P ∧ Border (products g b b b) (2 * mixed P) := by
  let T := products g b b b
  obtain ⟨w,p,D,hsep,ho,h0,hw⟩ := split_scheme hr hc hd
  have hcont : Continuous (threshold T) :=
    ((joinedValue_continuous T).comp (continuous_pi fun _ => continuous_apply _)).sub
      (continuous_pi fun _ => continuous_apply _)
  let U := {q | Sum.elim q (threshold T q) ∈ D}
  have hU : IsOpen U := ho.preimage
    (read_continuous.comp (continuous_id.prodMk hcont))
  have hn : U.Nonempty := by
    have he : Sum.elim (0 : Data (Products g b b b)) (threshold T 0) = 0 := by
      funext i; cases i <;> simp [threshold,joinedValue,bilinearValue,Function.comp_def]
    exact ⟨0,show Sum.elim (0 : Data (Products g b b b)) (threshold T 0) ∈ D by rwa [he]⟩
  obtain ⟨tail⟩ := hs.orthant_tail ht (predict_finite _ _ _) (splitChart T w) (threshold T)
    (Wire.encode w) p (split_value T w) hU hn (fun u => {z | Sum.elim u z ∈ D})
    (fun u hu => ⟨slice_open ho u,hu⟩) (fun u _ => hw u)
  obtain ⟨t,ht⟩ := tail.realized_on_tail.exists
  refine ⟨tail.path,tail.path_mem,_,ht,by simpa [comparisons,Entries,sq] using
    tail.comparisonCount_le,?_⟩
  exact tail.mem_rankClosure_of_restrictedJets T (uDir T tail.base) vDir
    (fun _ x i => Wire.slope (qDir T tail.base i) (w x))
    (fun _ x j => Wire.slope (wDir T tail.base j) (w x))
    (fun _ => split_slice T w tail.base _)
    (fun _ base hx => rank_mixed_only sideOf _ base _ _ (id : Fin tail.path.registers → _)
      hx (fun a => (hsep T tail.base a).1) (fun a => (hsep T tail.base a).2))

end MatrixComplexity.BatchedTop1
