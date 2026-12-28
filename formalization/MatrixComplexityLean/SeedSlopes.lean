import MatrixComplexityLean.SeedVariation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Two secants at a regular base point -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

abbrev puncture := 𝓝[>] (0:ℝ)
abbrev Vanishes (f : ℝ → ℝ) := Tendsto f puncture (𝓝 0)

/-- On a cell cut by the sign of the second derivative, the derivative
at zero is trapped by the slopes of the two neighboring chords. -/
theorem chords {f g : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (h : ∀ x ∈ Icc a c, HasDerivAt f (g x) x)
    (hm : MonotoneOn g (Icc a c) ∨ AntitoneOn g (Icc a c)) :
    let l := (f b-f a)/(b-a)
    let r := (f c-f b)/(c-b)
    min l r ≤ g b ∧ g b ≤ max l r := by
  have hc : ContinuousOn f (Icc a c) := fun x hx => (h x hx).continuousAt.continuousWithinAt
  have e := Icc_subset_Icc (le_refl a) hbc.le
  have e' := Icc_subset_Icc hab.le (le_refl c)
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f g hab (hc.mono e)
    (fun z hz => h z (e (Ioo_subset_Icc_self hz)))
  obtain ⟨v,hv,hf⟩ := exists_hasDerivAt_eq_slope f g hbc (hc.mono e')
    (fun z hz => h z (e' (Ioo_subset_Icc_self hz)))
  dsimp
  rw [← he,← hf]
  have hb : b ∈ Icc a c := ⟨hab.le,hbc.le⟩
  have hi := e (Ioo_subset_Icc_self hu)
  have hj := e' (Ioo_subset_Icc_self hv)
  rcases hm with hm|hm
  · exact ⟨min_le_of_left_le (hm hi hb hu.2.le),le_max_of_le_right (hm hb hj hv.1.le)⟩
  · exact ⟨min_le_of_right_le (hm hb hj hv.1.le),le_max_of_le_left (hm hi hb hu.2.le)⟩

theorem between_slopes {f g z : ℝ → ℝ} (hf : Vanishes f) (hg : Vanishes g)
    (hz : ∀ᶠ t in puncture, min (f t) (g t) ≤ z t ∧ z t ≤ max (f t) (g t)) :
    Vanishes z :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hf.min hg)
    (by simpa using hf.max hg) (hz.mono fun _ h => h.1) (hz.mono fun _ h => h.2)

/-- Data of a one-coordinate plot on the first band of a cylindrical
cell decomposition. No derivative convergence is imposed. -/
def Plot (z : ℝ → ℝ) :=
  ∃ a : ℝ, 0 < a ∧ ∃ f g : ℝ → ℝ → ℝ,
    (∀ x ∈ Icc (-a) a, Vanishes (fun t => f t x)) ∧
    ∀ᶠ t in puncture, g t 0 = z t ∧
      (∀ x ∈ Icc (-a) a, HasDerivAt (f t) (g t x) x) ∧
      (MonotoneOn (g t) (Icc (-a) a) ∨ AntitoneOn (g t) (Icc (-a) a))

theorem Plot.limit {z : ℝ → ℝ} (h : Plot z) : Vanishes z := by
  obtain ⟨a,ha,f,g,hf,he⟩ := h
  have hx : -a < 0 := neg_neg_of_pos ha
  have h₀ := hf 0 ⟨hx.le,ha.le⟩
  have h₁ := hf _ (left_mem_Icc.mpr (hx.trans ha).le)
  have h₂ := hf _ (right_mem_Icc.mpr (hx.trans ha).le)
  apply between_slopes (f := fun t => (f t 0 - f t (-a))/(0- -a))
    (g := fun t => (f t a - f t 0)/(a-0))
  · simpa using (h₀.sub h₁).div_const (0- -a)
  · simpa using (h₂.sub h₀).div_const (a-0)
  filter_upwards [he] with t ht
  rw [← ht.1]
  exact chords hx ha ht.2.1 ht.2.2

end MatrixComplexity.LimitedRandomness
