import MatrixComplexityLean.SeedPriceSumSquare

/-! # The weighted and equiprobable versions of the square-cost bound -/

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

variable [Fintype A] {D : Deck A ℝ n n n} {w : Law A} {c : ℝ}

theorem weighted_quadratic (top : Link.NoRetraction) (h : Valid (realRules false) D w c ε) :
    ∀ᵐ u : XY n n n → ℝ, ∀ s : Finset A, s ⊆ accept D (graphPoint u) →
      ε < w.mass s → n^4 ≤ 16*∑ i : s, (D i (graphPoint u)).gates^2 := by
  filter_upwards [h.generic real_smooth] with u hu
  intro s ha hw
  obtain ⟨N,H,hH⟩ := h.identifies real_smooth hu ha hw
  exact sum_square top hH.real

theorem uniform_quadratic [Nonempty A] (top : Link.NoRetraction)
    (hn : 0 < n) (he : 0 ≤ ε) (h : Valid (realRules false) D (uniform _) c ε) :
    ∀ᵐ u : XY n n n → ℝ, c-ε ≤ (uniform A).mass
      (event D u (fun m => n^4 ≤ 16*threshold (size A) ε*m^2)) := by
  filter_upwards [h.generic real_smooth] with u hu
  apply h.tail he real_smooth hu
  intro J inst M N H hk hH
  have hh := sum_square top hH.real
  rw [Finset.mul_sum] at hh
  obtain ⟨i,hi⟩ := pigeon (fun i => 16*M i^2) (by positivity : 0 < n^4) hh
  rw [hk] at hi
  exact ⟨i,hi.trans_eq (by ring)⟩

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
