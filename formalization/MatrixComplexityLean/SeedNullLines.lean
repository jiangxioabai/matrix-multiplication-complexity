import MatrixComplexityLean.SeedSmooth
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-! # A line section of a nonpersistent analytic zero set -/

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

theorem countable_points (S : Set ℝ) (h : ∀ t ∈ S, ∀ᶠ s in 𝓝[≠] t, s ∉ S) :
    S.Countable := by
  have hl : IsLindelof S := isLindelof_iff_lindelofSpace.mpr inferInstance
  apply hl.countable_of_isDiscrete
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro t ht
  obtain ⟨U,hu,ho,he⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h t ht))
  refine ⟨U,ho,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨he,ht⟩)⟩
  intro s hs
  exact mem_singleton_iff.mpr (by_contra fun h => hu hs.1 h hs.2)

theorem line_section (hf : AnalyticOnNhd ℝ f B) (hb : Convex ℝ B) (hu : U ⊆ B)
    (hv : ∀ z ∈ U, z+v ∈ B ∧ f (z+v) ≠ 0) (x : E) :
    {t : ℝ | t • v + x ∈ U ∧ f (t • v+x) = 0}.Countable := by
  let g := fun t : ℝ => t • v + x
  apply countable_points
  intro t ht
  have h0 := hu ht.1
  have h1 := (hv _ ht.1).1
  have ha : AnalyticOnNhd ℝ (fun s => f (g s)) (Icc t (t+1)) := by
    intro s hs
    have he : g s = (1-(s-t)) • g t + (s-t) • (g t+v) := by unfold g; module
    have hg : g s ∈ B := by
      rw [he]
      exact hb h0 h1 (by linarith [hs.2]) (sub_nonneg.mpr hs.1) (by ring)
    exact (hf _ hg).fun_comp (f:=g) ((analyticAt_id.fun_smul analyticAt_const).fun_add
      analyticAt_const)
  have hx := left_mem_Icc.mpr (lt_add_one t).le
  rcases (ha t hx).eventually_eq_zero_or_eventually_ne_zero with he|he
  · have hz : AnalyticOnNhd ℝ (fun _ : ℝ => (0:F)) (Icc t (t+1)) :=
      fun _ _ => analyticAt_const
    have h := ha.eqOn_of_preconnected_of_eventuallyEq hz isPreconnected_Icc hx he
      (right_mem_Icc.mpr (lt_add_one t).le)
    exact ((hv _ ht.1).2 (by simpa [g,add_smul,add_right_comm] using h)).elim
  exact he.mono fun _ hs hh => hs hh.2

end Stability

end MatrixComplexity.LimitedRandomness
