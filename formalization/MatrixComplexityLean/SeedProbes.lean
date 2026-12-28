import MatrixComplexityLean.SeedOrders
import MatrixComplexityLean.SeedEveryTest

/-! # Matching the analytic transverse derivatives with a trace's forward pass -/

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

namespace Singular

open Geometry

open Straight
variable {T : Type} [Fintype T] (S : Straight ℝ (XYZ p d q) T m) (u : XY p d q → ℝ)
local notation "ι" => RingHom.id ℝ

open Arcs

def probes (j : T) (e : Zed p q → ℝ) := S.res ι realOps (translate u e) j

theorem at_graph [Field F] (x : XY p d q → F) :
    translate x 0 = graphPoint x := by simp [translate,graphPoint]

theorem coord (u : XY p d q → ℝ) (x : Zed p q → ℝ) :
    AnalyticAt ℝ (translate u) x := by
  refine analyticAt_pi_iff.mpr ?_
  rintro (i|i)
  · exact analyticAt_const
  · exact analyticAt_const.fun_add (analytic_proj i _)

theorem analytic_test {e : Zed p q → ℝ} (h : S.valid ι realOps (translate u e)) (j : T) :
    AnalyticAt ℝ (probes S u j) e :=
  (h.res real_smooth j).fun_comp (f:=translate u) (coord u e)

theorem probe_deriv (e v : Zed p q → ℝ) (h : S.valid ι realOps (translate u e)) (j : T) :
    testSlope (probes S u j) v e =
      S.diff ι realOps (translate u e) (zz (XY p d q) ℝ (Zed p q) v) j := by
  let g (t : ℝ) := translate u (e+t • v)
  have hd : DVec g (zz (XY p d q) ℝ (Zed p q) v) 0 := by
    rintro (i|i)
    · exact hasDerivAt_const _ _
    · exact (hasDerivAt_pi.mp (deriv_shift e v 0) i).const_add (prodVal u i)
  have hf : g 0 = translate u e := by simp [g]
  have ht := valid.test_curve (S:=S) (f:=g) (t:=0) (by rw [hf]; exact h) real_smooth hd j
  rw [hf] at ht
  exact ((analytic_test S u h j).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (deriv_shift e v 0) (by simp)).unique ht

end Singular

end MatrixComplexity.LimitedRandomness
