import MatrixComplexityLean.SeedCoinLength
import MatrixComplexityLean.SeedCoinDeploy

/-! # A universal additive constant for the tape cost of any inner test -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Coin
open Deck Construction Rates Real
variable {a b c t u x y z η B D E G H J K M S T U V W X Y Z : ℝ}
    {s t₀ : Finset A} {f : A → ℕ}

theorem halfTwo : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [log_inv] at h
  linarith

theorem toll_le (hx : 1 ≤ x) (he : 0 < ε) (hu : ε ≤ 1) :
    tolerance x ε*fresh x ε ≤ 7/4 := by
  have hs := stretch_one x he hu
  have hp : 0 < stretch x ε := by linarith
  have h₁ : log x ≤ stretch x ε := le_max_left _ _
  have h₂ := log_le_sub_one_of_pos hp
  have hw : price x ε ≤ 4*stretch x ε := by
    change log x/log 2+log (stretch x ε)/log 2 ≤ _
    rw [← add_div,div_le_iff₀ logTwo]
    linarith [mul_le_mul_of_nonneg_left halfTwo hp.le]
  rw [tolerance,inv_mul_le_iff₀ (by positivity)]
  linarith [fresh_le hx he hu]

theorem deploy (h : Flat p d q (fresh x ε) m n (tolerance x ε)) (hx : 1 ≤ x)
    (he : 0 < ε) (hc : ε < c) (hc' : c ≤ 1) :
    ∃ P : Plan p d q, P.Valid c ε ∧ P.Limit m n ∧ P.pick.hit ≤ c-ε+3*tolerance x ε ∧
      P.mean ≤ (c-ε)*price x ε+13 ∧ P.length ≤ short x ε+fresh x ε := by
  obtain ⟨ht,hs,_⟩ := toll hx he
  obtain ⟨P,hp,hl,hu,hm,hh⟩ := h.promote (tolerance_pos x he) (tolerance_le x he)
    hc hc' ht hs
  have hv := hc.le.trans hc'
  refine ⟨P,hp,hl,hu,hm.trans ?_,hh⟩
  linarith [mul_le_mul_of_nonneg_left (fresh_le hx he hv) (sub_nonneg.mpr hc.le),
    toll_le hx he hv]

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
