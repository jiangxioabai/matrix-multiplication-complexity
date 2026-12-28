import MatrixComplexityLean.SeedInterior

/-! # From definable critical values to a stationary germ -/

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

namespace Link

variable {R b c t : ℝ} {x y z g : I → ℝ}

variable [CharZero K] {C : Finset ℝ} {u : X → ℝ} {w : I → ℝ}
  (b : Coordinates realOps K X I C u w)


/-- Evaluation data on the ball for an ordinary potential. Only the
ordinary chain rule for two types of parameter motion is needed. -/
structure Transfer (V : Valley I J R)
    (P : (I⊕J → K) → K) (G : (I⊕J → K) → I⊕J → K) : Prop where
  cost : ∀ y, ∀ᶠ r in puncture, b.L.read r (P y) = V.cost (down b.L r y)
  force : ∀ y, ∀ᶠ r in puncture, down b.L r (G y) = V.force (down b.L r y)
  time : ∀ y, (∀ᶠ r in puncture, down b.L r y ∈ disk (I⊕J) R) →
    b.D (P y) = dp (G y) (b.D.vec y)
  base : ∀ y, (∀ᶠ r in puncture, down b.L r y ∈ disk (I⊕J) R) →
    ∀ j, b.W j (P y) = dp (G y) ((b.W j).vec y)

theorem stationary (top : NoRetraction) (hR : 0 < R) (hC : R ∈ C)
    {V : Valley I J R} {P : (I⊕J → K) → K} {G : (I⊕J → K) → I⊕J → K}
    (H : Transfer b V P G) :
    ∃ y, (∀ᶠ r in puncture, down b.L r y ∈ disk (I⊕J) R) ∧
      Tiny b.L y ∧ G y = b.t • push (up b.L w) y := by
  obtain ⟨y,hy,hs⟩ := select V w top hR b.choose
  have hd : ∀ᶠ r in puncture, down b.L r y ∈ disk (I⊕J) R := hy.mono fun _ e => e.1
  have ht : ∀ᶠ r in puncture, b.L.read r b.t = r := b.time
  refine ⟨y,hd,becomes_tiny b (p:=P y) hR hC ?_ (H.time _ hd) (H.base _ hd) ?_⟩
  · apply crit_back
    filter_upwards [hy,H.force y,down_up b.L w,ht,
      read_grad b.L (up b.L w) b.t y (G y)] with r hc hf hw ht' he
    rw [he,hf,hw,ht']
    exact hc.2.2
  · refine (show Tendsto _ _ _ from hs).congr' ?_
    filter_upwards [H.cost y,down_up b.L w,ht,
      read_loss b.L (up b.L w) b.t (P y) y] with r hf hw ht' he
    rw [he,hf,hw,ht']
    rfl

end Link

end MatrixComplexity.LimitedRandomness
