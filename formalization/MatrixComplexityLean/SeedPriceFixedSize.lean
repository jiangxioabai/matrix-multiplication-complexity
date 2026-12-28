import MatrixComplexityLean.SeedPriceScale
import MatrixComplexityLean.SeedPriceExtra

/-! # Rounding the number of seeds for perfect completeness -/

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

def eligible (n : ℕ) (ε : ℝ) (s : ℕ) :=
  (n:ℝ)^2 ≤ ε*s ∧ ∃ h : NeZero s, @Fixed n s h ε

theorem nearCount (hn : 1 ≤ (n:ℝ)) (hδ : 0 < δ) (he : 0 < ε) (hu : ε ≤ 1)
    (hn' : 4/δ ≤ n)
    (h : 2*((1/ε+1)*exp 1) < ((n:ℝ)^(1/2:ℝ))^(δ/(2+δ))) :
    ∃ s, eligible n ε s ∧ ε*s ≤ (1+δ)*(n:ℝ)^2 := by
  let k := ⌈(1+δ/2)*(n:ℝ)^2⌉₊
  let s := ⌈(k:ℝ)/ε⌉₊
  have hp := zero_lt_one.trans_le hn
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hs : 0 < s := Nat.ceil_pos.mpr (by positivity)
  haveI : NeZero s := ⟨hs.ne'⟩
  have hl : (1+δ/2)*(n:ℝ)^2 ≤ k := Nat.le_ceil _
  have hh : (k:ℝ) < (1+δ/2)*(n:ℝ)^2+1 := Nat.ceil_lt_add_one (by positivity)
  have hg : (k:ℝ)/ε ≤ s := Nat.le_ceil _
  have hg' : (s:ℝ) < (k:ℝ)/ε+1 := Nat.ceil_lt_add_one (by positivity)
  have hk' : (k:ℝ) ≤ ε*s := by linarith [(div_le_iff₀ he).mp hg]
  have ht : k ≤ threshold s ε := le_trans (Nat.le_floor hk') (Nat.le_succ _)
  refine ⟨s,⟨by nlinarith [mul_nonneg hδ.le (sq_nonneg (n:ℝ))],⟨inferInstance,?_⟩⟩,?_⟩
  · refine finite hn he.le hk ht ?_ ?_ ?_ h
    · positivity
    · have hb : (1:ℝ) ≤ k := by exact_mod_cast hk
      rw [add_mul,one_mul,one_div,inv_mul_eq_div]
      linarith
    rw [div_mul_eq_mul_div,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith
  have ht' := (div_le_iff₀ hδ).mp hn'
  have hd := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith) hδ.le
  have h₁ := mul_lt_mul_of_pos_right hg' he
  rw [add_mul,div_mul_cancel₀ _ he.ne'] at h₁
  linarith

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
