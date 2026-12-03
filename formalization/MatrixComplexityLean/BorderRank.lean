import MatrixComplexityLean.BilinearAlgorithms
import Mathlib.Topology.Closure
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff

/-!
# Border-rank closure

This file records the topological-closure variant of border rank for
trilinear forms. It does not identify this closure with Zariski border rank.
-/

namespace MatrixComplexity
namespace BilinearAlgorithms

variable {K : Type*} [CommSemiring K]

/-- Trilinear forms on the three matrix spaces. -/
abbrev TrilinearForm (m n p : ℕ) :=
  Mat m n K → Mat n p K → Mat m p K → K

/-- The set of trilinear forms admitting a rank-`r` decomposition. -/
def FormsOfRankAtMost (m n p r : ℕ) : Set (TrilinearForm (K := K) m n p) :=
  {T | RankAtMost T r}

/-- Topological border rank: membership in the closure of forms of rank at most `r`. -/
def TopologicalBorderRankAtMost [TopologicalSpace K]
    {m n p : ℕ} (T : TrilinearForm (K := K) m n p) (r : ℕ) : Prop :=
  T ∈ closure (FormsOfRankAtMost (K := K) m n p r)

/-- Exact rank at most `r` implies topological border rank at most `r`. -/
theorem topologicalBorderRankAtMost_of_rankAtMost [TopologicalSpace K]
    {m n p r : ℕ} {T : TrilinearForm (K := K) m n p}
    (hT : RankAtMost T r) : TopologicalBorderRankAtMost T r :=
  subset_closure hT

/-- A continuous scalar invariant that vanishes on every rank-`r` form also
vanishes on their topological border-rank closure. -/
theorem continuous_invariant_eq_zero_of_topologicalBorderRankAtMost
    [TopologicalSpace K] [T2Space K]
    {m n p r : ℕ} {T : TrilinearForm (K := K) m n p}
    (I : TrilinearForm (K := K) m n p → K) (hI : Continuous I)
    (hzero : ∀ S, RankAtMost S r → I S = 0)
    (hT : TopologicalBorderRankAtMost T r) :
    I T = 0 := by
  have hsubset : FormsOfRankAtMost (K := K) m n p r ⊆ I ⁻¹' {0} := by
    intro S hS
    exact Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (hzero S hS))
  have hclosed : IsClosed (I ⁻¹' ({0} : Set K)) :=
    isClosed_singleton.preimage hI
  exact hclosed.closure_subset_iff.mpr hsubset hT

/-- The entrywise matrix-multiplication algorithm gives the same cubic
upper bound for topological border rank. -/
theorem matrixProductPairing_topologicalBorderRankAtMost [TopologicalSpace K]
    {m n p : ℕ} :
    TopologicalBorderRankAtMost
      (matrixProductPairing (K := K) (m := m) (n := n) (p := p)) (m * p * n) :=
  topologicalBorderRankAtMost_of_rankAtMost matrixProductPairing_rankAtMost

end BilinearAlgorithms
end MatrixComplexity
