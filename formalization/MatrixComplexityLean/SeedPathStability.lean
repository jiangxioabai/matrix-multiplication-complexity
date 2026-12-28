import MatrixComplexityLean.SeedFreeze
import MatrixComplexityLean.SeedTranslation

/-! # Generic stability for real or complex graph inputs -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

variable [RCLike F] {R : Rules F} {U V : Set (I → F)} {P Q : Bank F I}
  {f g : Signal F I} {out : (I → F) → Bill}
variable [Fintype I]
open Straight
local notation "ι" => RingHom.id F
variable {T : Type} [Fintype T] (S : Straight F I T m)

def Transcript (R : Rules F) (U : Set (I → F)) (b : Bill) :=
  ∃ P, History R U P b.gates b.work

theorem Transcript.freeze {b : Bill} (h : Transcript R U b) (hs : Smooth R.ops) :
    ∃ k, ∃ S : Straight F I (Fin k) b.gates, Frozen R.ops S U := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨k,S,hS⟩ := hP.frame hs
  exact ⟨k,S,hS.toFrozen⟩

theorem analytic_graph (x : XY p d q → F) : AnalyticAt F graphPoint x := by
  apply analyticAt_pi_iff.mpr
  rintro (i|i)
  · exact analytic_proj i x
  · exact Finset.analyticAt_fun_sum Finset.univ fun k _ =>
      (analytic_proj (.inl (i.1,k)) x).fun_mul (analytic_proj (.inr (k,i.2)) x)

theorem analytic_shift (x : XY p d q → F) : AnalyticAt F (translate x) 0 := by
  apply analyticAt_pi_iff.mpr
  rintro (i|i)
  · exact analyticAt_const
  · exact analyticAt_const.fun_add (analytic_proj i 0)

theorem shift_zero (x : XY p d q → F) : translate x 0 = graphPoint x := by
  simp [translate,graphPoint]

variable {U V : Set (XYZ p d q → F)} {P : Bank F (XYZ p d q)}
    {out : (XYZ p d q → F) → Bill} {u : XY p d q → F}
variable [MeasureSpace F] [BorelSpace F] [IsLocallyFiniteMeasure (volume : Measure F)]
    [Measure.IsAddLeftInvariant (volume : Measure F)]

theorem Transcript.generic {b : Bill} (h : Transcript R U b) (hs : Smooth R.ops) :
    ∀ᵐ x : XY p d q → F, graphPoint x ∈ U → ∀ᶠ z in 𝓝 x, graphPoint z ∈ U := by
  obtain ⟨k,S,hS⟩ := h.freeze hs
  let f (x : XY p d q → F) := S.res ι R.ops (graphPoint x)
  filter_upwards [Stability.persistent f] with x hh hx
  have ha : AnalyticAt F f x := analyticAt_pi_iff.mpr fun i =>
    ((hS.valid _ hx).res hs i).fun_comp (f:=graphPoint) (analytic_graph x)
  filter_upwards [hh ha.restrictScalars (hS.holds _ hx),
    (analytic_graph x).continuousAt.eventually (hS.localize _ hx)] with z hz hu using hu hz

end Machines

end MatrixComplexity.LimitedRandomness
