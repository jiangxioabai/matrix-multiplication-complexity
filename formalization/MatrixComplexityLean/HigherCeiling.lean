import MatrixComplexityLean.HigherPolar

/-! # Universal ceiling for every linear matrix flattening -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


namespace Flatten

open Matrix
variable {u v : ℕ}

/-- The maximum rank on simple tensors including zero. Each assignment of
the four independent arrays determines one such tensor. -/
def capacity (L : Format n d →ₗ[ℝ] Block u v) :=
  sSup (range (fun x => (chart L x).rank))

theorem capacity_spec (L : Format n d →ₗ[ℝ] Block u v) :
    IsGreatest (range (fun x => (chart L x).rank)) (capacity L) := by
  have h : BddAbove (range (fun x => (chart L x).rank)) := by
    refine ⟨v,?_⟩
    rintro _ ⟨x,rfl⟩
    exact rank_le_width _
  exact ⟨Nat.sSup_mem (range_nonempty _) h,fun _ hx => le_csSup h hx⟩

theorem theorem_5_3 (L : Format n d →ₗ[ℝ] Block u v) :
    (L (core n d)).rank ≤ (2+2*n^3+6*n*d+6*n^2*d) * capacity L := by
  obtain ⟨b,hb⟩ := (capacity_spec L).1
  obtain ⟨U,V,hu,hv,hl⟩ := factor_chart (chart_regular L b) hb
    (fun x => (capacity_spec L).2 ⟨x,rfl⟩)
  have he (t : Key n d) : L (atom t) = leibniz U V b (directions t) := by
    rw [← polarize L b,iter_congr _ hl,iter_mul _ hu hv]
  rw [core_eq,map_sum]
  simp_rw [he]
  exact sixteen U V b qDir kDir rDir zDir

end Flatten

end MatrixComplexity.TensorAttention
