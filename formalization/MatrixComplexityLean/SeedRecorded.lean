import MatrixComplexityLean.SeedDirections
import MatrixComplexityLean.SeedValley
import MatrixComplexityLean.SeedOperands

/-! # Rank of the actual records on a regular graph patch -/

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

open Straight
variable {T : Type} [Fintype T] (S : Straight ℝ (XYZ p d q) T m)
    (u : XY p d q → ℝ)
local notation "ι" => RingHom.id ℝ


theorem on_line (x : XY p d q → ℝ) :
    DVec (fun t : ℝ => graphPoint (u+t • x)) (base (jacobian u) x) 0 := by
  rintro (i|j)
  · exact Link.line _ _ _
  · have ht (k : Fin d) :=
      (Link.line u x (.inl (j.1,k))).fun_mul (Link.line u x (.inr (k,j.2)))
    simp only [zero_smul,add_zero] at ht
    have he := HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ => ht k)
    change HasDerivAt _ (prod2 u x j) _
    rw [prod2_swap]
    exact he

def holds := S.valid ι realOps (graphPoint u) ∧ S.res ι realOps (graphPoint u) = 0

theorem record_rank (h : ∀ᶠ v in 𝓝 u, holds S v) :
    linearSize (pull (S.record ι) u) ≤ 2*m := by
  let M := (S.operands ι).comp ((bare _ _ _).comp (base (jacobian u)))
  have hm : linearSize M ≤ 2*m := by simpa [Gates,two_mul] using (LinearMap.range M).finrank_le
  rw [pull,rank_adj]
  refine le_trans (size_ker (f:=M) ?_) hm
  intro x hx
  let f := fun t : ℝ => graphPoint (u+t • x)
  have hf : f 0 = graphPoint u := by simp [f]
  have ht : Tendsto (fun t : ℝ => u+t • x) (𝓝 0) (𝓝 u) := by
    simpa using (show Continuous (fun t : ℝ => u+t • x) by fun_prop).tendsto 0
  have he : S.valid ι realOps (f 0) := hf.symm ▸ h.self_of_nhds.1
  have hd := he.test_curve real_smooth (on_line u x)
  have h0 : S.diff ι realOps (f 0) (base (jacobian u) x) = 0 := by
    funext j
    apply (hd j).unique
    exact (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
      ((ht.eventually h).mono fun _ ha => congrFun ha.2 j)
  rw [Straight.diff,S.forward_bare _ _ _ _ hx] at h0
  funext i
  cases i with
  | inl i => exact congrFun hx i
  | inr i => exact congrFun h0 i

end Geometry

end MatrixComplexity.LimitedRandomness
