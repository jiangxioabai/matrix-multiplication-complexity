import MatrixComplexityLean.SeedCostEvent

/-! # Accepting tails in both ground fields -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Deck
variable [RCLike F] {R : Rules F} [Fintype A] [Fintype I] [Fintype J]
  {c ε : ℝ} {u : XY p d q → F} {x : XYZ p d q → F}

variable {D : Deck A F p d q} {w : Law A}

variable [Nonempty A]

/-- Theorem 7.1 over the reals, including the common event for (27).
This also allows free affine operations in the nonlinear lower bound. -/
theorem real_tail (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) (hε : 0 ≤ ε)
    {R : Rules ℝ} (hr : R.ops = realOps)
    {D : Deck A ℝ p d q} (h : Valid R D (uniform A) c ε) :
    ∀ᵐ u : XY p d q → ℝ, c-ε ≤ (uniform A).mass
      (event D u (Expensive p d q (threshold (size A) ε))) := by
  have hs : Smooth R.ops := hr.symm ▸ real_smooth
  filter_upwards [h.generic hs] with u hu
  apply h.tail hε hs hu
  intro J inst M N H hk hH
  rw [hr] at hH
  rw [← hk]
  exact max_cost hardy top hp hd hq (hk.symm ▸ threshold_pos _ _) hH.real

open Holomorphic in
theorem complex_tail (hardy : HardyCoordinates complexOps) (ho : LocalOpen) (cut : Hyperplane)
    (inter : Intersection)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) (hε : 0 ≤ ε)
    {D : Deck A ℂ p d q} (h : Valid complexRules D (uniform A) c ε) :
    ∀ᵐ u : XY p d q → ℂ, c-ε ≤ (uniform A).mass
      (event D u (ComplexCost p d q (threshold (size A) ε))) := by
  filter_upwards [h.generic complex_smooth] with u hu
  apply h.tail hε complex_smooth hu
  intro J inst M N H hk hH
  rw [← hk]
  exact complex_cost hardy ho cut inter hp hd hq (hk.symm ▸ threshold_pos _ _) hH

end Deck

end Machines

end MatrixComplexity.LimitedRandomness
