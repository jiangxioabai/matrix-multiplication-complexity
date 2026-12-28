import MatrixComplexityLean.SeedPriceMeans
import MatrixComplexityLean.SeedSquare

/-! # Decay of a potential on the remaining space of possible errors -/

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
variable [Fintype A] [Fintype X] [Fintype I] [Fintype J]
  {R : ℝ} {W V : SpaceV I} {D : X → I → ℝ} {s : Finset A}

def potential (R : ℝ) (W : SpaceV I) := if W = ⊥ then 0 else R^widthOf W

theorem potential_nonneg (hr : 1 ≤ R) (W : SpaceV I) : 0 ≤ potential R W := by
  unfold potential
  split <;> positivity

theorem potential_bound (hr : 1 ≤ R) (W : SpaceV I) :
    potential R W ≤ R^size I := by
  unfold potential
  split
  · positivity
  exact pow_le_pow_right₀ hr (by simpa [widthOf,size] using W.finrank_le)

theorem potential_mono (hr : 1 ≤ R) (h : V ≤ W) : potential R V ≤ potential R W := by
  by_cases hw : W=⊥
  · rw [bot_unique (h.trans hw.le),hw]
  rw [potential,potential,if_neg hw]
  split
  · positivity
  exact pow_le_pow_right₀ hr (Submodule.finrank_mono h)

theorem drop (hr : 1 ≤ R) (h : V < W) : potential R V ≤ potential R W/R := by
  have hh := zero_lt_one.trans_le hr
  rw [le_div_iff₀ hh,potential,potential,if_neg (ne_bot_of_gt h)]
  split
  · rw [zero_mul]; positivity
  rw [← pow_succ]
  exact pow_le_pow_right₀ hr (Submodule.finrank_lt_finrank_of_lt h)

def Tests (D : X → I → ℝ) (R : ℝ) :=
  ∀ v : I → ℝ, v ≠ 0 → avg (fun x => mark (dp (D x) v=0)) ≤ 1/R

def cutBy (W : SpaceV I) (a : I → ℝ) := W ⊓ LinearMap.ker (dotDual a)

theorem contract [Nonempty X] (hr : 1 ≤ R) (h : Tests D R) (W : SpaceV I) :
    avg (fun x => potential R (cutBy W (D x))) ≤ 2/R * potential R W := by
  by_cases hw : W = ⊥
  · simp [hw,cutBy,potential,constant]
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  have hp := potential_nonneg hr W
  have hh : 0 ≤ potential R W/R := by positivity
  have hl (x : X) : potential R (cutBy W (D x)) ≤ potential R W/R +
      potential R W * mark (dp (D x) v=0) := by
    by_cases he : dp (D x) v=0
    · rw [mark,if_pos he,mul_one]
      exact (potential_mono hr (show cutBy W (D x) ≤ W from inf_le_left)).trans
        (le_add_of_nonneg_left hh)
    rw [mark,if_neg he,mul_zero,add_zero]
    exact drop hr (lt_of_le_not_ge inf_le_left (fun hs => he (hs hv).2))
  apply (compare hl).trans
  rw [avg_add,constant,avg_scale]
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (h v hne) hp) _)
  exact le_of_eq (by ring)

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
