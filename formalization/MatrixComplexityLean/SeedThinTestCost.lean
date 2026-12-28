import MatrixComplexityLean.SeedThinBookCost
import MatrixComplexityLean.SeedThinInnerCost

/-! # All arithmetic before the two equality tests -/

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
open DeltaRule.RectangularRankPowerProgram
variable (T : Book k) (B : Book l) (R : Book r)
    (E : Layout n k p) (F : Layout p l s) (L : Layout p a u) (M : Layout d b v)
    (C : RectangularDecomposition a b a r)

variable {ρ : Rules ℝ} {K j : ℕ} {P : Bank ℝ I} (hc : Can.Constants P)
  (Z : (I → ℝ) → Triple n d) (hz : LineBank Z ⊆ P)

def gates (a d s u v K m n j : ℕ) := gramGates s d m + innerG a d u v K n j

def count (l₀ l₁ l₂ p d a b s u v K m n j : ℕ) :=
  (encWork (k*p) d (k*p) (T.bitsAt l₀) +
    (encWork (l*s) d (l*s) (B.bitsAt l₁) + gramWork s d m)) +
  (encWork (k*p) d (k*p) (T.bitsAt l₀) +
    innerW a b d u v K (bits r + R.bitsAt l₂) n j)

include hc hz
theorem second_cost {t : block T ⊕ R.Var → ℝ} (ht : ∀ i, Short j (t i))
    (hC : Few C K) {m₁ m₂ : ℕ} (hm : Fast ρ u v u m₁ m₁)
    (hn : Fast ρ v u (a*d) m₂ m₂) :
    Can ρ P (innerG a d u v K m₁ m₂)
      (encWork (k*p) d (k*p) (T.bitsAt j) +
        innerW a b d u v K (bits r + R.bitsAt j) m₁ m₂)
      {fun x => test₂ T R E L M C (Z x) t} := by
  let U (x) := T.reduce E (Z x) (t ∘ inl _ _)
  have h := T.cost (ρ:=ρ) hc Z hz E (t:=t ∘ inl _ _) (fun _ => ht _)
  have he := inner_cost (hc.more (show P ⊆ P ∪ LineBank U from subset_union_left)) U
    subset_union_right L M hC (h:=R.vec (t ∘ inr _ _)) (R.short (fun _ => ht _)) hm hn
  simpa only [Nat.zero_add] using! h.after he

theorem both_cost {t : block T ⊕ block B → ℝ} {w : block T ⊕ R.Var → ℝ}
    (ht : ∀ i, Short j (t i)) (hw : ∀ i, Short j (w i))
    (hC : Few C K) {m₀ m₁ m₂ : ℕ}
    (hg : Fast ρ d s d m₀ m₀) (hm : Fast ρ u v u m₁ m₁) (hn : Fast ρ v u (a*d) m₂ m₂) :
    Can ρ P (gates a d s u v K m₀ m₁ m₂)
      (count T B R j j j p d a b s u v K m₀ m₁ m₂)
      ({fun x => test₁ T B E F (Z x) t} ∪ {fun x => test₂ T R E L M C (Z x) w}) :=
  (norm_cost hc B F T E Z hz ht hg).pair (second_cost T R E L M C hc Z hz hw hC hm hn)

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
