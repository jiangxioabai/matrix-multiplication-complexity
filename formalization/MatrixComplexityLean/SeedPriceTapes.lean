import MatrixComplexityLean.SeedPricePathWork

/-! # Finite-dimensional arithmetic bounds for worst-input means on arbitrary tapes -/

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
open Coin
variable {P : Tape A p d q} {u : XY p d q → ℝ}
  {s : Finset A} {B W c ε : ℝ}

theorem arithmetic_tape [Countable A] (top : Link.NoRetraction) (h : P.Valid c ε)
    (hp : 0 < p) (hq : 0 < q) (hm : P.Mean P.gates B) (hw : P.Mean P.work W) :
    (c-ε)*d ≤ B ∧ 2*(d:ℝ)*(Deck.entries p d q * (c-ε)) ≤ (2*d+1)*W := by
  have ht : ∀ᵐ u : XY p d q → ℝ, ∀ i, Charged u (P.region i) (P.bill i) :=
    ae_all_iff.mpr fun i => leaf top (P.path i)
  obtain ⟨u,hu,hc⟩ := ((generic_nonzero (XY p d q)).and ht).exists
  have hj : ∀ᶠ z in 𝓝[<] c, (z-ε)*d ≤ B ∧
      2*(d:ℝ)*(Deck.entries p d q * (z-ε)) ≤ (2*d+1)*W := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨s,hs,he⟩ := h.complete _ (correct_graph u) _ hz
    refine ⟨le_trans ?_ (path_gates h hp hq hu hs hc hm),
      le_trans ?_ (path_work h hp hq hu hs hc hw)⟩
    · gcongr
    gcongr
  exact ⟨le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
      ((show Continuous (fun z : ℝ => (z-ε)*d) by fun_prop).tendsto c)) (hj.mono fun _ h => h.1),
    le_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
      ((show Continuous (fun z : ℝ => 2*(d:ℝ)*(Deck.entries p d q * (z-ε))) by fun_prop).tendsto c))
      (hj.mono fun _ h => h.2)⟩

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
