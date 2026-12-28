import MatrixComplexityLean.SeedNullSlabs

/-! # Almost everywhere persistence of analytic equalities -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Stability

open MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {B U : Set E} {v : E}
variable [MeasureSpace E] [BorelSpace E] [SFinite (volume : Measure E)]
  [Measure.IsAddLeftInvariant (volume : Measure E)]

theorem null_near {x : E} (hf : AnalyticAt ℝ f x) (hn : ¬∀ᶠ z in 𝓝 x, f z=0) :
    ∃ U ∈ 𝓝 x, ∀ᵐ z, z ∈ U → f z ≠ 0 := by
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  let B := Metric.ball x r
  have hb : IsOpen B := Metric.isOpen_ball
  have hx : B ∈ 𝓝 x := Metric.ball_mem_nhds _ hr
  have hy : ∃ y ∈ B, f y ≠ 0 := by
    by_contra! h
    exact hn ((eventually_mem_set.mpr hx).mono h)
  obtain ⟨y,hy,hn⟩ := hy
  let v := y-x
  have hv : Tendsto (fun z => z+v) (𝓝 x) (𝓝 y) := by
    simpa [v] using! (continuous_id.add continuous_const : Continuous (fun z : E => z+(y-x))).tendsto x
  have hg : ∀ᶠ z in 𝓝 x, z ∈ B ∧ z+v ∈ B ∧ f (z+v) ≠ 0 :=
    (eventually_mem_set.mpr hx).and (hv.eventually
      ((eventually_mem_set.mpr (hb.mem_nhds hy)).and ((ha hy).continuousAt.eventually_ne hn)))
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp hg
  exact ⟨U,ho.mem_nhds hx,slab (f:=f) (v:=v) (fun _ h => ha h) (convex_ball x r)
    (fun _ h => (hu h).1) ho (fun _ h => (hu h).2)⟩


theorem persistent (f : E → F) :
    ∀ᵐ x, AnalyticAt ℝ f x → f x = 0 → ∀ᶠ z in 𝓝 x, f z = 0 := by
  let S := {x | AnalyticAt ℝ f x ∧ ¬∀ᶠ z in 𝓝 x, f z = 0}
  choose! U hU hm using fun x (hx : x ∈ S) => null_near hx.1 hx.2
  obtain ⟨s,hs,hc,hh⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s:=S) (f:=U) (fun x hx => mem_nhdsWithin_of_mem_nhds (hU x hx))
  haveI := hc.to_subtype
  have he : ∀ᵐ z, ∀ x : s, z ∈ U x → f z ≠ 0 := ae_all_iff.mpr fun x => hm x (hs x.2)
  filter_upwards [he] with z he hz h0
  by_contra h
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hh (show z ∈ S from ⟨hz,h⟩))
  obtain ⟨hx,hu⟩ := mem_iUnion.mp hx
  exact he ⟨x,hx⟩ hu h0

end Stability

end MatrixComplexity.LimitedRandomness
