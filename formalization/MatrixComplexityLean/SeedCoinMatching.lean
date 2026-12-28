import MatrixComplexityLean.SeedCoinSupply

/-! # Two uniform-test implementations achieving the two optimal bit rates -/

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
open DeltaRule.RectangularRankPowerProgram
variable {a b c t u x y z η B D E G H J K M S T U V W X Y Z : ℝ}
    {s t₀ : Finset A} {f : A → ℕ}
variable {e w g : ℕ → ℝ} {j₀ : ℕ → ℕ}
theorem Flat.uniformPlan (h : Flat p d q j m n η) (hη : η ≤ ε)
    (hc : c ≤ 1) : ∃ P : Plan p d q, P.Valid c ε ∧ P.Limit m n ∧ P.length ≤ j := by
  obtain ⟨D,hD,hg,hw⟩ := h
  let P : Plan p d q := ⟨.stop true,.stop false,j,D,hD.computes⟩
  refine ⟨P,⟨?_,?_⟩,⟨hg,hw⟩,by simp [P,Plan.length,Flip.length]⟩
  · intro x hx
    simpa [P,Plan.chance,Flip.hit] using hc.trans (hD.complete x hx)
  intro x hx
  simpa [P,Plan.chance,Flip.hit] using (hD.sound x hx).trans hη

def Sufficient (w e : ℕ → ℝ) (K β G H : ℝ) :=
  ∃ (a b : ℕ → ℕ) (s t : ℕ → ℝ), NatUpper a G ∧ NatUpper b H ∧
    (∀ᶠ n : ℕ in atTop, ∃ P Q : Plan n n n,
      P.Valid (w n) (e n) ∧ Q.Valid (w n) (e n) ∧ P.Limit (a n) (b n) ∧
        Q.Limit (a n) (b n) ∧ P.mean ≤ s n ∧ Q.length ≤ t n) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      s n ≤ ((w n-e n)*(K+β)+δ)*lg n ∧ t n ≤ (K+β+δ)*lg n

theorem sufficient (hs : Schedule w e β) (hk : 0 < K) :
    Sufficient w e K β (cost K) (max 2 (cost K)) := by
  obtain ⟨a,b,ha,hb,h⟩ := hs.supply hk
  refine ⟨a,b,fun n => (w n-e n)*count K e n+10,fun n => count K e n,ha,hb,?_,?_⟩
  · filter_upwards [h,hs.valid,hs.den hk] with n hn he hv
    obtain ⟨ht,hl,_⟩ := toll hv.2.1 he.1
    obtain ⟨P,hP,hb,_,hm,_⟩ := hn.promote hv.2.2.1 (tolerance_le _ he.1) he.2.1 he.2.2 ht hl
    obtain ⟨Q,hQ,hb',hq⟩ := hn.uniformPlan hv.2.2.2 he.2.2
    refine ⟨P,Q,hP,hQ,hb,hb',hm.trans ?_,by exact_mod_cast hq⟩
    have hh : err K e n * count K e n ≤ (7:ℝ)/4 :=
      toll_le hv.2.1 he.1 (he.2.1.le.trans he.2.2)
    linarith
  intro δ hδ
  filter_upwards [hs.length_bound hk (half_pos hδ) 0,hs.valid,
    lg_large.eventually (eventually_ge_atTop (10/(δ/2)))] with n hn he hl
  have h₁ := (div_le_iff₀ (half_pos hδ)).mp hl
  have h₂ : w n-e n ≤ 1 := by linarith [he.1,he.2.2]
  refine ⟨?_,by linarith⟩
  linarith [mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr he.2.1.le),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ lg n*(δ/2) by linarith)]

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
