import MatrixComplexityLean.SeedExpectedRate

/-! # Enumeration, measured rank and the uncut lower bound -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Rates
open Deck Construction Real DeltaRule.RectangularRankPowerProgram
variable {F : Type} [RCLike F] {R : Rules F} {e : ℕ → Setup}
    {P D Q H X Y Z K G B : ℝ}
    {u : Use} {b : Risk}

def charge (z : Setup) (H : ℝ) := phi z.p z.d z.q H

theorem price_lower (h : Shape e P D Q K) (hx : Achievable R e .gates b X)
    {E : ℕ → ℕ → Prop} (he : ∀ n, Tail R (e n) (E n))
    {f : ℕ → ℝ} (hf : PowerGrowth f H) (hh : 0 ≤ H) (ha : ∀ n, 1 ≤ f n)
    {C : ℝ} (hc : 0 < C)
    (cost : ∀ n m, E n m → charge (e n) (f n) ≤ C*m) : optimum P D Q H ≤ X :=
  tail_rate h hx he (phi_rate h.hp h.hd h.hq hh h.p h.d h.q hf
    (growing_one h.p) (growing_one h.d) (growing_one h.q) (Eventually.of_forall ha)) hc cost

theorem full_price (h : Shape e P D Q K) (hx : Achievable R e .gates b X)
    {E : ℕ → ℕ → Prop} (he : ∀ n, Tail R (e n) (E n))
    {C : ℝ} (hc : 0 < C)
    (cost : ∀ n m, E n m → charge (e n)
      (target (e n).p (e n).q (e n).need) ≤ C*m) : compression P D Q K ≤ X :=
  price_lower h hx he (target_rate h.p h.q h.k) (le_max_left _ _)
    (fun n => Nat.one_le_cast.mpr (target_pos (e n).hp (e n).hq (e n).hk)) hc cost

def Setup.event (z : Setup) := Expensive z.p z.d z.q z.need

theorem real_event (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    {R : Rules ℝ} (hr : R.ops = realOps) (z : Setup) : Tail R z z.event := by
  intro A hv
  simpa only [size,Fintype.card_fin] using!
    real_tail hardy top z.hp z.hd z.hq z.he hr hv

theorem enum_lower (h : Shape e P D Q K) (hx : Achievable R e .gates b X)
    (he : ∀ n, Tail R (e n) (e n).event) : rankOmega P D Q-K ≤ X := by
  have hg := rho_rate h.hp h.hd h.hq h.p h.d h.q
    (growing_one h.p) (growing_one h.d) (growing_one h.q)
  apply tail_rate h hx he (hg.div h.k) (show (0:ℝ) < 4 by norm_num)
  intro n m hm
  apply (div_le_iff₀ (Nat.cast_pos.mpr (e n).hk)).mpr
  simpa only [mul_right_comm (4:ℝ) (m:ℝ)] using hm.full

theorem capped_lower (h : Shape e P D Q K) (hx : Achievable R e .gates b X)
    (he : ∀ n, Tail R (e n) (e n).event) :
    let z := area P Q K
    optimum P D Q (min z (max (D+z/2) (D+z-min P Q))) ≤ X := by
  have h0 : 0 ≤ area P Q K := le_max_left _ _
  exact price_lower h hx he (capped_rate h.p h.d h.q (target_rate h.p h.q h.k))
    (le_min h0 (le_max_of_le_left (add_nonneg h.hd (div_nonneg h0 (by norm_num)))))
    (fun n => reduced_one (Nat.one_le_cast.mpr (e n).hd)
      (Nat.one_le_cast.mpr (target_pos (e n).hp (e n).hq (e n).hk)))
    (show (0:ℝ) < 72 by norm_num) (fun _ _ h => h.measured)

end Rates

end Machines

end MatrixComplexity.LimitedRandomness
