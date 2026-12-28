import MatrixComplexityLean.SeedPriceMass

/-! # Theorem B.1, both arithmetic lower bounds for arbitrary seed laws -/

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
def billed (D : Deck A ℝ p d q) (u : XY p d q → ℝ) (a : A) : ℝ≥0∞ :=
  if graphPoint u ∈ yes (D a) then (D a (graphPoint u)).work else 0

theorem unitSum (D : Deck A ℝ p d q) (u : XY p d q → ℝ) (a : A) :
    (∑ i, (change D u i).indicator (1 : A → ℝ≥0∞) a) = (flags u (yes (D a))).card := by
  simp only [Set.indicator,change,Pi.one_apply,Set.mem_setOf_eq]
  rw [Finset.sum_boole]
  simp

theorem safe_work {a : A} (hs : Safe D a u) :
    2*(d:ℝ≥0∞)*(∑ i, (change D u i).indicator 1 a) ≤ (2*d+1)*billed D u a := by
  rw [unitSum,billed]
  split
  · exact_mod_cast (hs ‹_›).2
  rw [flags_empty (by assumption)]
  simp

theorem work_price (h : Random D μ c ε) (hp : 0 < p) (hq : 0 < q)
    (hu : ∀ i, u i ≠ 0) (he : 0 ≤ ε) (hs : ∀ᵐ a ∂μ, Safe D a u) :
    2*(d:ℝ≥0∞)*(Deck.entries p d q * ENNReal.ofReal (c-ε)) ≤
      (2*d+1)*∫⁻ a, billed D u a ∂μ := by
  have hh : (Deck.entries p d q:ℝ≥0∞) * ENNReal.ofReal (c-ε) ≤
      ∫⁻ a, ∑ i, (change D u i).indicator (1 : A → ℝ≥0∞) a ∂μ := by
    rw [lintegral_finsetSum Finset.univ (f:=fun i => (change D u i).indicator 1)
      (fun i _ => measurable_one.indicator (change_meas h.toObserved u i))]
    have ht : Deck.entries p d q = Fintype.card (XYZ p d q) := by simp [Deck.entries,XYZ,XY,Raw,Zed]
    rw [ht,← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i _
    rw [lintegral_indicator_one (change_meas h.toObserved _ _)]
    exact public_mass h hp hq hu he _
  apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*(d:ℝ≥0∞)))
  rw [← lintegral_const_mul' _ _ (by finiteness),← lintegral_const_mul' _ _ (by finiteness)]
  exact lintegral_mono_ae (hs.mono fun _ => safe_work)

theorem arithmetic [IsProbabilityMeasure μ] (top : Link.NoRetraction)
    (h : Random D μ c ε) (hp : 0 < p) (hq : 0 < q) (he : 0 ≤ ε) :
    ∀ᵐ u : XY p d q → ℝ, ENNReal.ofReal (c-ε) ≤
        μ {a | graphPoint u ∈ yes (D a) ∧ d ≤ (D a (graphPoint u)).gates} ∧
      2*(d:ℝ≥0∞)*(Deck.entries p d q * ENNReal.ofReal (c-ε)) ≤
        (2*d+1)*∫⁻ a, billed D u a ∂μ := by
  filter_upwards [safe_ae top h,generic_nonzero (XY p d q)] with u hs hu
  exact ⟨large_chance h hp hq hu he hs,work_price h hp hq hu he hs⟩

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
