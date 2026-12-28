import MatrixComplexityLean.SeedTight
import MatrixComplexityLean.SeedSweep

/-! # Measuring error codimension by two linear forms -/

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

namespace Geometry

namespace Double

theorem two_measures (A : MapV ℝ I J) (B : MapV ℝ I X)
    (a b : Module.Dual ℝ (I → ℝ))
    (h : ∀ w, A w=0 → a w=0 → b w=0 → B w=0) :
    widthOf ((LinearMap.ker A).map B) ≤ 2 := by
  let C := (LinearMap.ker A).subtype
  let D := (a.prod b).comp C
  have ht : linearSize D ≤ 2 := by simpa using (LinearMap.range D).finrank_le
  have he : LinearMap.range (B.comp C) = (LinearMap.ker A).map B := by
    rw [LinearMap.range_comp,Submodule.range_subtype]
  rw [← he]
  refine le_trans (size_ker (f:=D) ?_) ht
  intro w hw
  exact h w w.property (congrArg Prod.fst hw) (congrArg Prod.snd hw)

variable {L : MapV ℝ (XYZ p d q) I} {u : XY p d q → ℝ}
    {E : MapV ℝ (Fin 2) (Fin p)} {F : MapV ℝ (Fin 2) (Fin q)}

theorem kills_left {w : I → ℝ} (e : MapV ℝ (Fin 2) (Fin p))
    (h : adj ((slope L u).comp (base (0 : MapV ℝ (Fin p × Fin d) (Fin d × Fin q)))) w = 0) :
    rowsP L u e w=0 := by
  let A := base (0 : MapV ℝ (Fin p × Fin d) (Fin d × Fin q))
  have hx (v) : dp (A v) (pull L u w) = 0 := by
    rw [pull,← adj_spec]
    change dp ((slope L u).comp A v) w = _
    rw [adj_spec,h,dp_nil]
  have hy : Link.left (pull L u w) = 0 := by
    apply ext_dp
    intro v
    have hg := hx v
    rw [Link.pair] at hg
    change dp v _ + dp 0 _ = 0 at hg
    rw [nil_dp,add_zero,dp_comm] at hg
    rwa [nil_dp]
  funext k
  change adj e (pieceL k (pull L u w)) = 0
  rw [show pieceL k (pull L u w)=0 from funext fun i => congrFun hy (i,k),map_zero]

theorem kills_right {w : I → ℝ} (f : MapV ℝ (Fin 2) (Fin q))
    (h : adj ((slope L u).comp (zz (Fin p × Fin d) ℝ (Fin d × Fin q))) w = 0) :
    colsR L u f w=0 := by
  let A := zz (Fin p × Fin d) ℝ (Fin d × Fin q)
  have hx (v) : dp (A v) (pull L u w) = 0 := by
    rw [pull,← adj_spec]
    change dp ((slope L u).comp A v) w = _
    rw [adj_spec,h,dp_nil]
  have hy : Link.right (pull L u w) = 0 := by
    apply ext_dp
    intro v
    have hg := hx v
    rw [Link.pair] at hg
    change dp 0 _ + dp v _ = 0 at hg
    rw [nil_dp,zero_add,dp_comm] at hg
    rwa [nil_dp]
  funext k
  change adj f (pieceR k (pull L u w)) = 0
  rw [show pieceR k (pull L u w)=0 from funext fun j => congrFun hy (k,j),map_zero]

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
