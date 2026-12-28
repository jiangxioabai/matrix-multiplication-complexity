import MatrixComplexityLean.SeedCoinFiniteLower

/-! # An absolute three-bit loss in the converse to Theorem E.2 -/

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
theorem price_near (hx : 0 < x) (hy : 4 ≤ y) (hu : x ≤ 4*y) (he : 0 < ε) :
    price x ε ≤ price y ε + 3 := by
  have hp : 0 < y := by linarith
  have h₂ : log (4:ℝ) = 2*log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    ring
  have hh := log_le_log hx hu
  rw [log_mul (by norm_num : (4:ℝ) ≠ 0) hp.ne'] at hh
  have h₁ := log_le_log (by norm_num : (0:ℝ)<4) hy
  have hw : max (log x) (1/ε) ≤ 2*max (log y) (1/ε) := by
    apply max_le <;> linarith [le_max_left (log y) (1/ε),le_max_right (log y) (1/ε),logTwo]
  have hv (z : ℝ) : 0 < max (log z) (1/ε) := lt_max_of_lt_right (by positivity)
  have hl := log_le_log (hv _) hw
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) (hv _).ne'] at hl
  unfold price lg
  rw [← add_div,← add_div,div_le_iff₀ logTwo,add_mul,div_mul_cancel₀ _ logTwo.ne']
  linarith

namespace Tape
variable {a b c t u x y z η B D E G H J K M S T U V W X Y Z : ℝ}
    {s t₀ : Finset A} {f : A → ℕ}
variable {P : Tape A p d q} {x₀ : XYZ p d q → ℝ} {u₀ : XY p d q → ℝ}


theorem first_lower [Countable A] (h : P.Valid c ε)
    (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) (hs : 16 ≤ p*q)
    (hb : P.Limit P.gates (2*(d:ℝ)))
    (he : 0 < ε) (hc : ε < c) (hc' : c ≤ 1)
    (hm : P.Mean P.depth B) : (c-ε)*price (p*q) ε - 3 ≤ B := by
  let r := p*q/3
  have hu := h.budget hardy top hp hd hq hb (r:=r) (by omega) (by omega) he hc hc' hm
  have hh := price_near (by positivity : 0 < (p:ℝ)*q)
    (show (4:ℝ) ≤ r by exact_mod_cast (show 4 ≤ r by omega))
    (by exact_mod_cast show p*q ≤ 4*r by omega) he
  linarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hc.le)]
end Tape

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
