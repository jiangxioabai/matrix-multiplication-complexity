import MatrixComplexityLean.SeedNullLines

/-! # Eliminating exceptional zeros by translation and Fubini -/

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

theorem by_lines (S : Set E) (hs : MeasurableSet S)
    (h : ∀ x, {t : ℝ | t • v + x ∈ S}.Countable) : volume S = 0 := by
  have hp : MeasurableSet {x : E × ℝ | x.2 • v + x.1 ∉ S} :=
    hs.compl.preimage (show Continuous (fun x : E × ℝ => x.2 • v + x.1) by fun_prop).measurable
  have ht : ∀ᵐ t : ℝ, ∀ᵐ x : E, t • v+x ∉ S := by
    apply (Measure.ae_ae_comm (p:=fun x t => t • v+x ∉ S) hp).mp
    apply Eventually.of_forall
    intro x
    rw [ae_iff]
    simp only [not_not]
    exact (h x).measure_zero _
  obtain ⟨t,hh⟩ := ht.exists
  rw [ae_iff] at hh
  simp only [not_not] at hh
  rwa [← measure_preimage_add volume (t • v) S]

theorem slab (hf : AnalyticOnNhd ℝ f B) (hb : Convex ℝ B) (hu : U ⊆ B)
    (ho : IsOpen U) (hv : ∀ z ∈ U, z+v ∈ B ∧ f (z+v) ≠ 0) :
    ∀ᵐ x, x ∈ U → f x ≠ 0 := by
  have he : IsOpen {z | z ∈ U ∧ f z ≠ 0} := by
    rw [isOpen_iff_mem_nhds]
    exact fun z hz => (eventually_mem_set.mpr (ho.mem_nhds hz.1)).and
      ((hf _ (hu hz.1)).continuousAt.eventually_ne hz.2)
  have hm : MeasurableSet {z | z ∈ U ∧ f z = 0} := by
    convert ho.measurableSet.diff he.measurableSet using 1
    ext z
    simp only [mem_diff,mem_setOf]
    tauto
  rw [ae_iff]
  simp only [not_forall,exists_prop,not_not,ne_eq]
  exact by_lines _ hm (line_section hf hb hu hv)

end Stability

end MatrixComplexity.LimitedRandomness
