import MatrixComplexityLean.SeedThinFits

/-! # Removing strict rank slack and treating the zero-randomness endpoint -/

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
structure Regime (A K Y B D : ℝ) : Prop where
  pos : 0 < A
  lt : A < 1
  nonneg : 0 ≤ K
  high : K ≤ 2*(1-A)
  low : 1-K/2 ≤ Y
  top : Y ≤ 1
  b : 0 ≤ B
  byCap : B ≤ Y
  c : 0 ≤ D
  ca : D ≤ A
  rank : rankOmega B D B ≤ 2*(Y-(1-K/2))

def bound (A K Y B D : ℝ) :=
  max (max (rankOmega (Y-B) (A-D) (Y-B)) (rankOmega A (1-K/2) A))
    (rankOmega (A-D) (Y-B) (B+A))

theorem empty_base (e : ℕ → Setup) (he : 0 < ε) : nearFits e 0 0 0 0 ε := by
  have hg : Grows (fun _ => 1) 0 := by simpa [Grows] using PowerGrowth.const (c:=1) zero_lt_one
  let C : Core := ⟨1,1,1,1⟩
  refine ⟨C,fun _ => 0,0,0,0,0,
    ⟨NatUpper.const 0,?_,?_,?_,?_,⟨0,?_⟩,?_,?_⟩,?_⟩
  · simpa using hg
  · simpa using hg
  · simpa using hg
  · simpa using hg
  · simpa using NatUpper.const 1
  · exact Eventually.of_forall fun n => by rw [pow_zero]; exact (e n).hk
  · exact Eventually.of_forall fun n => by rw [pow_zero]; exact (e n).hk
  simp [he.le]

namespace Regime

variable (h : Regime A K Y B D)
theorem room (h : Regime A K Y B D) :
    0 ≤ 1-Y ∧ 0 ≤ Y-(1-K/2)-B ∧ (1-Y ≤ 1) ∧ B ≤ 1 ∧ D ≤ 1 ∧ Y-(1-K/2)-B ≤ 1 := by
  have hl := (omega_pairs h.b h.c h.b).2.2.trans h.rank
  have ht := h.top
  have he := h.high
  have hb := h.b
  have ha := h.pos
  exact ⟨by linarith,by linarith,by linarith,h.byCap.trans ht,h.ca.trans h.lt.le,by linarith⟩

theorem choose (h : Regime A K Y B D) (hk : Grows (fun n => (e n).need) K)
    (he : 0 < ε) (hu : ε < 1) : nearFits e (1-Y) B D (Y-(1-K/2)-B) ε := by
  obtain ⟨ht,hz,ht',hb',hd',hz'⟩ := h.room
  rcases h.nonneg.eq_or_lt with hf|hf
  · subst K
    have hb := h.b
    have hy : Y = 1 := by linarith [h.low,h.top]
    have hb₀ : B = 0 := by linarith
    have hc : D = 0 := by linarith [h.c, (omega_pairs h.b h.c h.b).1.trans h.rank]
    simpa [hy,hb₀,hc] using empty_base e he
  let ξ := 1-ε/2
  have h₀ : 0 < ξ := by unfold ξ; linarith
  have hn : ξ*K < K := by nlinarith [show ξ < 1 by unfold ξ; linarith]
  have h₁ : 2*(ξ*(1-Y))+2*(ξ*B+ξ*(Y-(1-K/2)-B)) < K :=
    lt_of_eq_of_lt (by ring) hn
  have h₂ : 2*(ξ*(1-Y))+rankOmega (ξ*B) (ξ*D) (ξ*B) < K := by
    rw [omega_scale h.b h.c h.b h₀.le]
    linarith [mul_le_mul_of_nonneg_left h.rank h₀.le]
  obtain ⟨C,l,t,a,b,z,hi,h₃,h₄,h₅,h₆⟩ :=
    choose_base hk (mul_nonneg h₀.le ht) (mul_nonneg h₀.le h.b)
      (mul_nonneg h₀.le h.c) (mul_nonneg h₀.le hz) h₁ h₂ (half_pos he)
  have H (x y : ℝ) (hp : 0 ≤ x) (hq : x ≤ 1) (hx : ξ*x-ε/2 ≤ y ∧ y ≤ ξ*x+ε/2) :
      x-ε ≤ y ∧ y ≤ x+ε := by
    unfold ξ at hx
    constructor <;> nlinarith [hx.1,hx.2]
  exact ⟨C,l,t,a,b,z,hi,H _ _ ht ht' h₃,H _ _ h.b hb' h₄,H _ _ h.c hd' h₅,H _ _ hz hz' h₆⟩
end Regime

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
