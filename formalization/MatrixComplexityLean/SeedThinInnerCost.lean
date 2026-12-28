import MatrixComplexityLean.SeedThinProductCost

/-! # An explicit gate and work budget for the second scalar equality -/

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
variable {ρ : Rules ℝ} {P : Bank ℝ I} {K : ℕ}
    (hc : Can.Constants P) (Z : (I → ℝ) → Triple p d) (hz : LineBank Z ⊆ P)
    (L : Layout p a u) (M : Layout d b v) {f : Fin a × Fin b → ℝ}
    {g : Fin b × Fin a → ℝ} {w : Zed a a → ℝ}

open DeltaRule.RectangularRankPowerProgram

structure Few (C : RectangularDecomposition a b a r) (K : ℕ) : Prop where
  left : Colours K C.left
  right : Colours K C.right
  output : Colours K C.output

def innerG (a d u v K m n : ℕ) :=
  linearG a d u v K + ((m+u*u)+(n+n+v*(a*d)))

def innerW (a b d u v K l m n : ℕ) :=
  linearW a b d u v K l + ((m+u*u*2)+(n+n+v*(a*d)*2)+1)

include hc hz
theorem inner_cost {C : RectangularDecomposition a b a r} (hC : Few C K)
    {h : Fin r → ℝ} (hh : ∀ t, Short l (h t))
    (hm : Fast ρ u v u m m) (hn : Fast ρ v u (a*d) n n) :
    Can ρ P (innerG a d u v K m n) (innerW a b d u v K (bits r+l) m n)
      {fun x => innerTest L M (Z x) C h} := by
  let f := blend h C.left
  let g := blend h C.right
  let w := blend h C.output
  let Q := P ∪ (portXY L M Z f g ∪ portCB L Z w)
  have hP : P ⊆ Q := subset_union_left
  have h₁ : portXY L M Z f g ⊆ Q := subset_union_left.trans subset_union_right
  have h₂ : portCB L Z w ⊆ Q := subset_union_right.trans subset_union_right
  simp only [innerTest,regroup]
  exact (forms_cost hc Z hz L M (hC.left.group hh) (hC.right.group hh)
    (hC.output.group hh)).after ((data_cost (hc.more hP) Z L M h₁ h₂ hm).sub
      (actual_cost (hc.more hP) Z (hz.trans hP) L M h₁ h₂ hn))

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
