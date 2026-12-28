import MatrixComplexityLean.SeedPriceAverage

/-! # Taking expectations in the almost-everywhere arithmetic bounds -/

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
    {u : XY p d q → ℝ} {c ε B W : ℝ}

theorem gate_price (h : Random D μ c ε) (hp : 0 < p) (hq : 0 < q)
    (hu : ∀ i, u i ≠ 0) (he : 0 ≤ ε) (hs : ∀ᵐ a ∂μ, Safe D a u) :
    (d:ℝ≥0∞)*ENNReal.ofReal (c-ε) ≤ ∫⁻ a, ((D a (graphPoint u)).gates:ℝ≥0∞) ∂μ := by
  let i : XYZ p d q := .inr (⟨0,hp⟩,⟨0,hq⟩)
  apply (mul_le_mul_of_nonneg_left (public_mass h hp hq hu he i) (by positivity : 0 ≤ (d:ℝ≥0∞)) |>.trans)
  rw [← lintegral_indicator_one (change_meas h.toObserved u i),
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono_ae
  filter_upwards [hs] with a ha
  by_cases hi : a ∈ change D u i
  · have hv := (Finset.mem_filter.mp (show i ∈ flags u (yes (D a)) from hi)).2.1
    rw [Set.indicator_of_mem hi,Pi.one_apply,mul_one]
    exact_mod_cast (ha hv).1 ⟨i,hi⟩
  rw [Set.indicator_of_notMem hi,mul_zero]
  exact bot_le

def Caps (D : Deck A ℝ p d q) (μ : Measure A) (B W : ℝ) :=
  (∀ x, (∫⁻ a, ((D a x).gates:ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal B) ∧
  (∀ x, (∫⁻ a, ((D a x).work:ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal W)

theorem worst_mean [IsProbabilityMeasure μ] (top : Link.NoRetraction)
    (h : Random D μ c ε) (hp : 0 < p) (hq : 0 < q) (he : 0 ≤ ε) (hc : ε < c)
    (hb : 0 ≤ B) (hw : 0 ≤ W) (H : Caps D μ B W) :
    (c-ε)*d ≤ B ∧ 2*(d:ℝ)*(Deck.entries p d q*(c-ε)) ≤ (2*d+1)*W := by
  obtain ⟨u,hs,hu⟩ := ((safe_ae top h).and (generic_nonzero (XY p d q))).exists
  have h₁ := (gate_price h hp hq hu he hs).trans (H.1 _)
  have h₂ : (∫⁻ a, billed D u a ∂μ) ≤ ENNReal.ofReal W := by
    refine le_trans ?_ (H.2 (graphPoint u))
    apply lintegral_mono
    intro a
    rw [billed]
    split
    · exact le_rfl
    exact bot_le
  have h₃ := (work_price h hp hq hu he hs).trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have h₄ := ENNReal.toReal_mono (by finiteness) h₁
  have h₅ := ENNReal.toReal_mono (by finiteness) h₃
  rw [mul_comm]
  have hg := sub_nonneg.mpr hc.le
  constructor
  · simpa [ENNReal.toReal_ofReal hb,ENNReal.toReal_ofReal hg] using h₄
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness)] at h₅
  simpa [ENNReal.toReal_ofReal hw,ENNReal.toReal_ofReal hg] using h₅

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
