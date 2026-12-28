import MatrixComplexityLean.SeedPriceSlices
import MatrixComplexityLean.SeedPriceChoose
import MatrixComplexityLean.SeedCoinDeploy

/-! # A square verifier with three leading arithmetic passes and controlled extra work -/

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
open Construction DeltaRule.RectangularRankPowerProgram Real
variable {R Z t c η : ℝ}

def overhead (n l : ℕ) := 2*(n*Can.extra l) + Can.extra (l*l) + 2*n+1

theorem single_test (w : Pair n l) (ρ : Rules ℝ) :
    Checks ρ n (3*n^2 + overhead n l)
      (fun x : XYZ n n n → ℝ => dp (weightPair w) (errorOf x) = 0) := by
  have hj : Can ρ (start _ _) n (n*(n+Can.extra l)+n*(n+Can.extra l)+n*2) {joined w} := by
    have hh := ((can_left w ρ).pair (can_right w ρ)).after
      (Can.dot (Can.initial.more subset_union_left) (left w) (right w)
        (fun i => Or.inr (Or.inl (mem_range_self i))) (fun i => Or.inr (Or.inr (mem_range_self i))))
    simpa [size] using! hh
  have hh := ((can_answer w ρ).pair hj).check (fun _ : Unit => answer w)
    (fun _ => joined w) (by simp) (by simp)
  simp only [value]
  rw [show 3*n^2 + overhead n l =
      n*n+Can.extra (l*l)+(n*(n+Can.extra l)+n*(n+Can.extra l)+n*2)+1 by unfold overhead; ring]
  simpa [size] using! hh

def alphabet (n : ℕ) := 2*side (1/2) n
def time (n : ℕ) := 3*n^2+overhead n (alphabet n)
def Fixed (n s : ℕ) [NeZero s] (η : ℝ) :=
  ∃ D : Deck (Fin s) ℝ n n n, Deck.Valid (realRules false) D (uniform _) 1 η ∧
    Budget D n ∧ ∀ i x, (D i x).work ≤ time n

theorem assemble [NeZero s] (hη : 0 ≤ η) (hk : k ≤ threshold s η)
    (f : Fin s → Pair n (alphabet n)) (hf : Separates weightPair f k) :
    Fixed n s η := by
  choose D hc hd using fun i => single_test (f i) (realRules false)
  refine ⟨D,⟨hc,?_,?_⟩,fun i x => (hd i x).2.1,fun i x => (hd i x).2.2⟩
  · intro x hx
    rw [← (uniform (Fin s)).all]
    exact Law.mono _ fun i _ => (Deck.mem _ _).mpr ((hd i x).1.mpr
      (by simp [(error_zero _).mp hx,dp]))
  intro x hx
  by_contra! hb
  have hu := (Deck.cut hη _).mp hb
  rw [size,Fintype.card_fin] at hu
  refine (hf _ (mt (error_zero x).mpr hx)).not_ge ((hk.trans hu).trans
    (Finset.card_le_card ?_))
  exact fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (hd i x).1.mp ((Deck.mem _ _).mp hi)⟩

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
