import MatrixComplexityLean.SeedThinOuterCost
import MatrixComplexityLean.SeedThinScalar

/-! # Applying bounded digit weights to the two stages of the norm test -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Thin
open Construction
variable {ρ : Rules ℝ} {P Q : Bank ℝ I} (hc : Can.Constants P)
  (Z : (I → ℝ) → Triple p d) (hz : LineBank Z ⊆ P)

variable (B : Book a) (D : Layout p a r)
include hc hz in
theorem Book.cost {t : block B → ℝ} (ht : ∀ i, Short l (t i)) :
    Can ρ P 0 (encWork (a*r) d (a*r) (B.bitsAt l))
      (LineBank fun x => B.reduce D (Z x) t) :=
  outer_cost hc Z hz D (f:=B.vec (t ∘ inl _ _)) (g:=B.vec (t ∘ inr _ _))
    (B.short (fun _ => ht _)) (B.short (fun _ => ht _))

variable (T : Book k) (E : Layout n k p) (z : (I → ℝ) → Triple n d) (hz' : LineBank z ⊆ P)
include hc hz'

theorem norm_cost {t : block T ⊕ block B → ℝ} (ht : ∀ i, Short l (t i))
    (hm : Fast ρ d r d m m) :
    Can ρ P (gramGates r d m) (encWork (k*p) d (k*p) (T.bitsAt l) +
      (encWork (a*r) d (a*r) (B.bitsAt l)+gramWork r d m))
      {fun x => test₁ T B E D (z x) t} := by
  let U (x) := T.reduce E (z x) (t ∘ inl _ _)
  let V (x) := B.reduce D (U x) (t ∘ inr _ _)
  have h := T.cost (ρ:=ρ) hc z hz' E (t:=t ∘ inl _ _) (fun _ => ht _)
  have he := B.cost (ρ:=ρ) (hc.more (show P ⊆ P ∪ LineBank U from subset_union_left)) U
    subset_union_right D (t:=t ∘ inr _ _) (fun _ => ht _)
  have hg := gram_cost (hc.more (show P ⊆ (P ∪ LineBank U) ∪ LineBank V from
    subset_union_left.trans subset_union_left)) V subset_union_right hm
  simpa only [Nat.zero_add] using! h.after (he.after hg)

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
