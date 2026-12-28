import MatrixComplexityLean.SeedPriceObserved

/-! # The local accounting bounds hold for almost all inputs, almost surely in the seed -/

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
structure Random (D : Deck A ℝ p d q) (μ : Measure A) (c ε : ℝ) : Prop extends Observed D where
  computes : ∀ᵐ a ∂μ, Computes (realRules false) (D a)
  complete : ∀ x, Correct x → ENNReal.ofReal c ≤ μ {a | x ∈ yes (D a)}
  sound : ∀ x, ¬Correct x → μ {a | x ∈ yes (D a)} ≤ ENNReal.ofReal ε

def Safe (D : Deck A ℝ p d q) (a : A) (u : XY p d q → ℝ) :=
  graphPoint u ∈ yes (D a) → Charged u (yes (D a)) (D a (graphPoint u))

theorem safe_meas (h : Observed D) :
    MeasurableSet {z : A × (XY p d q → ℝ) | Safe D z.1 z.2} := by
  unfold Safe Charged
  apply MeasurableSet.imp (h.answer.preimage graph_meas)
  simp_rw [← Finset.card_pos]
  exact (MeasurableSet.imp (measurableSet_lt measurable_const (count_meas h))
    (measurableSet_le measurable_const (h.gates.comp graph_meas))).inter
    (measurableSet_le (measurable_const.mul (count_meas h))
      (measurable_const.mul (h.work.comp graph_meas)))

theorem safe_ae [SFinite μ] (top : Link.NoRetraction) (h : Random D μ c ε) :
    ∀ᵐ u : XY p d q → ℝ, ∀ᵐ a ∂μ, Safe D a u := by
  apply (Measure.ae_ae_comm (p:=Safe D) (safe_meas h.toObserved)).mp
  filter_upwards [h.computes] with a ha
  exact (charged_tree top ha .empty).mono fun _ h => h (mem_univ _)

def change (D : Deck A ℝ p d q) (u : XY p d q → ℝ) (i : XYZ p d q) :=
  {a | i ∈ flags u (yes (D a))}

theorem change_meas (h : Observed D) (u : XY p d q → ℝ) (i : XYZ p d q) :
    MeasurableSet (change D u i) :=
  (each_flag h i).preimage (measurable_id.prodMk measurable_const)

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
