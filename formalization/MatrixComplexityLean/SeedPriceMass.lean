import MatrixComplexityLean.SeedPriceLaws

/-! # Mass of accepting paths sensitive to each input coordinate -/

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
open scoped ENNReal
variable [MeasurableSpace A] {μ : Measure A} {D : Deck A ℝ p d q}
    {u : XY p d q → ℝ} {c ε : ℝ}
theorem persistent_mass (h : Random D μ c ε) (hp : 0 < p) (hq : 0 < q)
    (hu : ∀ i, u i ≠ 0) (i : XYZ p d q) :
    μ {a | ∀ᶠ n in atTop, tweak u i n ∈ yes (D a)} ≤ ENNReal.ofReal ε := by
  let S (k : ℕ) := {a | ∀ n ≥ k, tweak u i n ∈ yes (D a)}
  have hm : Monotone S := fun _ _ hh _ hx n hn => hx n (hh.trans hn)
  have he : {a | ∀ᶠ n in atTop, tweak u i n ∈ yes (D a)} = ⋃ k, S k := by
    ext; simp [eventually_atTop,S]
  rw [he,hm.measure_iUnion]
  exact iSup_le fun k => (measure_mono (show S k ⊆ {a|tweak u i k ∈ yes (D a)} from
    fun a ha => ha k le_rfl)).trans (h.sound _ (incorrect hp hq hu i k))

theorem public_mass (h : Random D μ c ε) (hp : 0 < p) (hq : 0 < q)
    (hu : ∀ i, u i ≠ 0) (he : 0 ≤ ε) (i : XYZ p d q) :
    ENNReal.ofReal (c-ε) ≤ μ (change D u i) := by
  let E := {a | ∀ᶠ n in atTop, tweak u i n ∈ yes (D a)}
  have hsub : {a | graphPoint u ∈ yes (D a)} ⊆ change D u i ∪ E := by
    intro a ha
    by_cases hh : a ∈ E
    · exact Or.inr hh
    exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hh⟩)
  rw [ENNReal.ofReal_sub _ he,tsub_le_iff_right]
  exact (h.complete _ (correct_graph u)).trans ((measure_mono hsub).trans
    ((measure_union_le _ _).trans (add_le_add_right (persistent_mass h hp hq hu i) _)))

theorem large_chance (h : Random D μ c ε) (hp : 0 < p) (hq : 0 < q)
    (hu : ∀ i, u i ≠ 0) (he : 0 ≤ ε) (hs : ∀ᵐ a ∂μ, Safe D a u) :
    ENNReal.ofReal (c-ε) ≤
      μ {a | graphPoint u ∈ yes (D a) ∧ d ≤ (D a (graphPoint u)).gates} := by
  let i : XYZ p d q := .inr (⟨0,hp⟩,⟨0,hq⟩)
  apply (public_mass h hp hq hu he i).trans
  apply measure_mono_ae
  filter_upwards [hs] with a ha hi
  have hv := (Finset.mem_filter.mp (show i ∈ flags u (yes (D a)) from hi)).2.1
  exact ⟨hv,(ha hv).1 ⟨i,hi⟩⟩

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
