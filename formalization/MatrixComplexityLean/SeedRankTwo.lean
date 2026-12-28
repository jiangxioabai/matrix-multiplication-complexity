import MatrixComplexityLean.SeedBothEdges
import MatrixComplexityLean.SeedCentral
import MatrixComplexityLean.SeedLowerRoom

/-! # Admissible linear errors in the presence of a nonzero two by two minor -/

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

theorem rank_two_endpoint (h : ∀ᶠ x in 𝓝 u, holds S x)
    (hd : 0 < d) (hm : m ≤ 2*d)
    (hr : ∀ᶠ x in 𝓝 u, linearSize (pull (S.record ι) x) ≤ linearSize (pull (S.record ι) u))
    {M : Zed p q → ℝ} (hn : M ∈ normals (S.record ι) u) (he : ¬rankOne M) :
    room S u 2 := by
  obtain ⟨E,F,hb⟩ := normalize he
  obtain ⟨v,hv,rfl⟩ := hn
  have ht := record_rank S u h
  have o : Origin (S.record ι) u E F v := origin_of hv hb hr (by omega)
  exact paired_room S u E F h (o.limited hd (o.central h hm hd))

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
