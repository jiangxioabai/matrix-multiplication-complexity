import MatrixComplexityLean.SeedFibreDimension

/-! # Local projection dimension of a germ contained in a linear subspace -/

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

namespace Dimension
open Slice
local notation "ι" => RingHom.id ℝ
variable {f : (I → ℝ) → A → ℝ} {E : Set (I → ℝ)}

open Module
theorem inside {W : Subspace I} (he : ∀ᶠ x in 𝓝 0, x ∈ E → x ∈ W) :
    AtMost E (finrank ℝ W) := by
  refine ⟨{x | x ∈ E → x ∈ W},he,?_⟩
  intro b hb P
  by_contra h
  have ht : W.map P = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    apply (nonempty_iff_ne_empty.mpr h).mono
    apply interior_mono
    exact Set.image_mono fun _ hx => hx.2 hx.1
  have hr : finrank ℝ (W.map P) ≤ finrank ℝ W := Submodule.finrank_map_le _ _
  rw [ht,finrank_top,finrank_pi,Fintype.card_fin] at hr
  exact hb.not_ge hr

end Dimension

end MatrixComplexity.LimitedRandomness
