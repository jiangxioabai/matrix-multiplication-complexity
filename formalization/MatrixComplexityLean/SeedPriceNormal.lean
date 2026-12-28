import MatrixComplexityLean.SeedFirstCriterion
import MatrixComplexityLean.SeedSquare

/-! # Projections onto at most twice the inner dimension are submersions somewhere -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Accounting
open Deck Geometry
variable [Fintype I] [Fintype J]
variable {L : MapV ℝ (XYZ p d q) I} {u : XY p d q → ℝ}

theorem rank_of_onto (M : MapV ℝ I J) (h : Function.Surjective M) :
    linearSize M = size J := by
  rw [linearSize,LinearMap.range_eq_top.mpr h,finrank_top,Module.finrank_pi]

theorem onto_of_rank (M : MapV ℝ I J) (h : linearSize M = size J) :
    Function.Surjective M := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_pi]
  exact h

theorem somewhere (h : Function.Surjective L) (hs : size I ≤ 2*d) :
    ∃ x, Function.Surjective (slope L x) := by
  obtain ⟨U,V,_,⟨u,hu⟩,_,_,hc⟩ := common_box (T:=fun _ : Unit => I)
    (fun _ => L) isOpen_univ univ_nonempty
  have ht := hc ()
  have hr := normal_width (ht.flat u (ht.inside hu))
  have he := records_count L u
  rw [rank_of_onto L h] at he
  have hz : normals L u = ⊥ := by
    by_contra hh
    obtain ⟨M,hm,i,j,h₀⟩ := nonzero_matrix hh
    have he' := (Nat.mul_le_mul_left d (enough hm h₀)).trans hr
    have hp : 0 < widthOf (normals L u) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨M,hm⟩,
        fun e => h₀ (congrFun (congrArg Subtype.val e) (i,j))⟩
    omega
  refine ⟨u,onto_of_rank _ ?_⟩
  rw [hz,widthOf,finrank_bot,Nat.add_zero,pull,rank_adj] at he
  exact he

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
