import MatrixComplexityLean.SeedThinBlend

/-! # Strict secant inequality and the uncompressed Gram gap -/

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
open DeltaRule.RectangularRankPowerProgram Rates Real
variable {T A B D H V U Z X Y G K E W S J : ℝ} {f g h l v s : ℕ → ℕ}
    {e : ℕ → Setup} {C : Core}

/-- Only the existence part of Coppersmith's rectangular bound is used. -/
def PositiveDual := ∃ t : ℝ, 0 < t ∧ t < 1 ∧ full t ≤ 2

theorem gap_gram (ha : 0 ≤ A) (hu : A ≤ 1) :
    gramRate A ≤ full A-(1-A)^2 := by
  have ht := sub_nonneg.mpr hu
  have hw : rankOmega A 1 1 = full A := (rankOmega_rotate 1 A 1).symm
  have hm := omega_convex ha zero_le_one zero_le_one ha zero_le_one (le_refl 0) ha ht
  rw [show A * A + (1-A)*A = A by ring,show A*1 + (1-A)*1 = 1 by ring,
    show A*1 + (1-A)*0 = A by ring,hw] at hm
  have hb := mul_le_mul_of_nonneg_left
    (omega_le_of_upper (weighted_entrywise ha zero_le_one (le_refl 0))) ht
  unfold gramRate
  nlinarith [mul_le_mul_of_nonneg_left (full_ge ha) ht]

theorem secant (hp : PositiveDual) (ha : 0 ≤ A) (hw : 2 < full A) (hk : 0 < K)
    (hx : K ≤ 2*(1-A)) :
    full A-K < compression 1 A 1 K := by
  obtain ⟨t,ht,_,hf⟩ := hp
  have ht' : t < A := by
    by_contra! hh
    exact hw.not_ge ((omega_le le_rfl hh le_rfl zero_le_one ht.le zero_le_one).trans hf)
  let x := 1-K/2
  have hx' : 0 ≤ x := by unfold x; linarith
  have hv : 0 < 1-x := by unfold x; linarith
  have hh := sub_pos.mpr ht'
  have hy := add_nonneg hh.le (mul_nonneg ht.le hv.le)
  have hy' : 0 ≤ A-t*x := by linarith
  have hv' := mul_nonneg ha hv.le
  have he := omega_convex hx' ha hx' zero_le_one ht.le zero_le_one hh.le hv'
  rw [show (A-t)*x+A*(1-x)*1=A-t*x by ring,
    show (A-t)*A+A*(1-x)*t=A*(A-t*x) by ring,rescale ha hy'] at he
  rw [square_formula hk.le,alpha,max_eq_right hx']
  change full A-K < rankOmega x A x
  have he' := mul_le_mul_of_nonneg_left hf hv'
  unfold full at he'
  apply lt_of_mul_lt_mul_left _ hh.le
  have h₁ : 0 < (1-x)*t*(full A-2) := mul_pos (mul_pos hv ht) (sub_pos.mpr hw)
  rw [show K = 2*(1-x) by unfold x; ring]
  linarith

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
