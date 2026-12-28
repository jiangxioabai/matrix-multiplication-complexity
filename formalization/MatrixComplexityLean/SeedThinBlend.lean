import MatrixComplexityLean.SeedThinFlat

/-! # Interpolation between permutations of the Gram shape -/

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

def full (A : ℝ) := rankOmega 1 A 1
def gramRate (A : ℝ) := rankOmega A 1 A

theorem full_ge (ha : 0 ≤ A) : 2 ≤ full A := by
  have h := (omega_pairs zero_le_one ha zero_le_one).2.2
  unfold full
  linarith

theorem gramBlend (ha : 0 ≤ A) (ha' : A < 1) (hb : 0 ≤ B) (hu : B ≤ 1-A) (hv : V ≤ A) :
    rankOmega V (1-B) (B+A) ≤ gramRate A := by
  have hh := sub_pos.mpr ha'
  have hg : 0 ≤ B/(1-A) := by positivity
  have ht := sub_nonneg.mpr ((div_le_one hh).mpr hu)
  have h := omega_convex ha zero_le_one ha ha ha zero_le_one ht hg
  have e : rankOmega A A 1 = gramRate A := rankOmega_rotate _ _ _
  rw [e,show (1-B/(1-A))*A + B/(1-A)*A = A by ring,
    show (1-B/(1-A))*1 + B/(1-A)*A = 1-B by field_simp; ring,
    show (1-B/(1-A))*A + B/(1-A)*1 = B+A by field_simp; ring] at h
  unfold gramRate at *
  exact (omega_le hv le_rfl le_rfl ha (by linarith) (by positivity)).trans
    (h.trans (by exact le_of_eq (by ring)))

theorem rescale (ha : 0 ≤ A) (hb : 0 ≤ B) : rankOmega B (A*B) B = B*full A := by
  simpa only [mul_one,mul_comm A B,full] using omega_scale zero_le_one ha zero_le_one hb

theorem proportional (ha : 0 < A) (ha' : A < 1) (hk : 0 ≤ K) (hu : K ≤ 2*(1-A)) :
    let B := K/full A
    Regime A K 1 B (A*B) ∧ bound A K 1 B (A*B) ≤ max (full A-K) (gramRate A) := by
  have hw := full_ge ha.le
  have hw' : 0 < full A := by linarith
  let B := K/full A
  have hb : 0 ≤ B := by unfold B; positivity
  have hh : B ≤ 1-A := (div_le_iff₀ hw').mpr
    (by nlinarith [mul_nonneg (sub_nonneg.mpr ha'.le) (show 0 ≤ full A-2 by linarith)])
  have he : B*full A = K := div_mul_cancel₀ _ hw'.ne'
  have h₁ : rankOmega (1-B) (A-A*B) (1-B) = full A-K := by
    rw [show A-A*B = A*(1-B) by ring,rescale ha.le (by linarith),sub_mul,he,one_mul]
  have h₂ : rankOmega A (1-K/2) A ≤ gramRate A :=
    omega_le le_rfl (by linarith) le_rfl ha.le zero_le_one ha.le
  have h₃ := gramBlend ha.le ha' hb hh (sub_le_self A (mul_nonneg ha.le hb))
  change Regime A K 1 B (A*B) ∧ _
  refine ⟨⟨ha,ha',hk,hu,by linarith,le_rfl,hb,by linarith,by positivity,
    mul_le_of_le_one_right ha.le (by linarith),?_⟩,?_⟩
  · rw [rescale ha.le hb,he]
    linarith
  exact max_le (max_le_max h₁.le h₂) (h₃.trans (le_max_right _ _))

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
