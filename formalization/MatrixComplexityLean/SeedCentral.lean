import MatrixComplexityLean.SeedOrigin
import MatrixComplexityLean.SeedGateTotal
import MatrixComplexityLean.SeedGraphValue

/-! # The conormal pencil determined by a saturated path -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Geometry

namespace Double

open Straight
variable {T : Type} [Fintype T] (S : Straight ℝ (XYZ p d q) T m)
    (u : XY p d q → ℝ)
local notation "ι" => RingHom.id ℝ

local notation "ℜ" => Records m T
local notation "Λ" => S.record ι
local notation "J₀" => base (jacobian u)
local notation "φ" => S.forward ι realOps (graphPoint u)
local notation "y₀" => S.run ι realOps (graphPoint u)

variable {S u} {E : MapV ℝ (Fin 2) (Fin p)} {F : MapV ℝ (Fin 2) (Fin q)}

theorem Origin.has_prices {v : ℜ → ℝ} (o : Origin (S.record ι) u E F v)
    (h : ∀ᶠ x in 𝓝 u, holds S x) (hm : m ≤ 2*d) : openPrice S v := by
  intro x
  filter_upwards [o.around x (eventually_eventually_nhds.mpr h)] with t ht
  obtain ⟨_,hne,hh,hr⟩ := ht
  exact ⟨_,actually_priced S _ hr (by rw [hh.rank]; omega) _ hne⟩

theorem Origin.central {v : ℜ → ℝ} (o : Origin (S.record ι) u E F v)
    (h : ∀ᶠ x in 𝓝 u, holds S x) (hm : m ≤ 2*d) (hd : 0 < d) :
    limitedPair (rowsP (S.record ι) u E) (colsR (S.record ι) u F) (lead (S.record ι) E F) := by
  have hp := o.has_prices h hm
  apply pencil_small _ _ _ hd o.indep v o.baseId o.zeroL o.zeroR (formula S u) (low_nonzero S hp)
  intro x
  filter_upwards [o.around x (eventually_eventually_nhds.mpr h),formula_eq S u hp x] with t ht hf
  obtain ⟨he,hne,hh,hr⟩ := ht
  have hg := actually_priced S _ hr (by rw [hh.rank]; omega) _ hne
  exact (hf _ hg).trans (move_value (S.record ι) u E F _ hne he)

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
