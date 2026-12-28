import MatrixComplexityLean.SeedCoinMarkov
import MatrixComplexityLean.SeedCoinThreshold

/-! # Fair-bit prices from expected arithmetic limits -/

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
theorem lg_le_price (hx : 0 < x) (he : 0 < ε) :
    lg (x/ε) ≤ price x ε := by
  have hh := Real.log_le_log (by positivity : 0 < 1/ε) (le_max_right (log x) (1/ε))
  rw [show log (1/ε) = -log ε by rw [one_div,log_inv]] at hh
  unfold price lg
  rw [log_div hx.ne' he.ne',← add_div]
  apply div_le_div_of_nonneg_right _ logTwo.le
  linarith

namespace Tape
variable {P : Tape A n n n}

theorem Valid.floor [Countable A] (h : P.Valid c ε) (hardy : HardyCoordinates realOps)
    (top : Link.NoRetraction) (hn : 0 < n) (he : 0 < ε) (hc : ε+δ < c) (hc' : c ≤ 1)
    (hd : 0 < δ) (hγ : 0 ≤ γ) (hγ' : γ ≤ 2) (hr : (r:ℝ) ≤ (n:ℝ)^γ) (hr' : 1 < r)
    (hm : P.Mean P.gates B) (hb : 144*B ≤ δ*(n:ℝ)^cost γ) :
    (∀ X, P.Mean P.depth X → (c-ε-δ)*lg (r/ε) ≤ X) ∧
    (∀ X, P.Limit P.depth X → lg (r/ε) ≤ X) := by
  obtain ⟨u,hu⟩ := P.generic.exists
  obtain ⟨s,hs,hm',hg⟩ := h.cheap u hm (by positivity) hd hb
  have hh := h.many hardy top hn he.le hγ hγ' hu hs hg hr
  have hx : 0 < c-ε-δ := by linarith
  obtain ⟨hl,i,hi,hk⟩ := hh.lower hr' he (by linarith) hx (by linarith) (by linarith)
  refine ⟨fun _ hX => le_trans ?_ (hl.trans (hX _ _ hs)),
    fun _ hX => hk.trans (hX _ _ (hs i hi))⟩
  exact mul_le_mul_of_nonneg_left (lg_le_price (by positivity) he) hx.le
end Tape

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
