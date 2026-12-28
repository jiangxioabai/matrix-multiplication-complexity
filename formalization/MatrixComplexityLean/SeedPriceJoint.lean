import MatrixComplexityLean.SeedPriceDigits
import MatrixComplexityLean.SeedPriceExtra

/-! # The same fair-bit family attains both arithmetic constants and the additive bit bound -/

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
open Coin

theorem joint (he : 0 < ε) (hc : ε < c) (hc' : c ≤ 1) :
    ∃ P : ∀ n, Plan n n n, ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      (P n).Valid c ε ∧ (P n).Limit n (time n) ∧
      (time n:ℝ) ≤ (3+δ)*(n:ℝ)^2 ∧ ((P n).length:ℝ) ≤ digitCap n ∧
      (P n).mean ≤ (c-ε)*price ((n:ℝ)^2) ε + 16 ∧
      ∀ x, (P n).expectation x (fun b => b.gates) ≤ (c-ε+δ)*n ∧
        (P n).expectation x (fun b => b.work) ≤ (3*(c-ε)+δ)*(n:ℝ)^2 := by
  have hv := hc.le.trans hc'
  have ok := (fair he hv).and (tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2:ℝ)))
  obtain ⟨k,hk⟩ := eventually_atTop.1 ok
  haveI : ∀ n, Nonempty (Plan n n n) := fun _ =>
    ⟨⟨.stop false,.stop false,0,fun _ _ => ⟨false,0,0⟩,fun _ => .leaf false (fun _ _ => rfl)⟩⟩
  choose! P hP hb hp hm hh using fun n hn => deploy (hk n hn).1
    (twice_large (hk n hn).2).1 he hc hc'
  refine ⟨P,fun δ hδ => ?_⟩
  have hd : 0 < δ/4 := by positivity
  filter_upwards [eventually_ge_atTop k,eventually_log_ge (1/ε),eventually_log_ge (1/(δ/4)),
    time_le hd] with n hn hl hl' ht
  have hu := (hk n hn).2
  have hi : (P n).pick.hit ≤ c-ε+δ/4 := (hp n hn).trans
    (by linarith [tolerate hu he hd hl'])
  refine ⟨hP n hn,hb n hn,ht.trans (by gcongr; linarith),?_,?_,?_⟩
  · exact (Nat.cast_le.mpr (hh n hn)).trans (by rw [Nat.cast_add]; exact cap hu he hv hl)
  · have hf := price_near (x:=twice n) (y:=(n:ℝ)^2)
      (by linarith [(twice_large hu).1]) (by nlinarith) (by unfold twice; nlinarith) he
    linarith [hm n hn,mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hc.le)]
  intro x
  obtain ⟨hg,hw⟩ := Plan.bills (hb n hn) x
  refine ⟨hg.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),?_⟩
  apply hw.trans
  apply (mul_le_mul_of_nonneg_left ht (P n).pick.range.1).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right (P n).pick.range.2 hδ.le]

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
