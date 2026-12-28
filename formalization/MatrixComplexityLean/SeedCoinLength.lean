import MatrixComplexityLean.SeedCoinReading

/-! # Rounding fair-bit lengths and internal error probabilities -/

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

def width (x : ℝ) := ⌈lg x⌉₊

theorem width_le (hx : 1 ≤ x) : (width x:ℝ) ≤ lg x+1 :=
  (Nat.ceil_lt_add_one (div_nonneg (log_nonneg hx) logTwo.le)).le

theorem width_ge (x : ℝ) : lg x ≤ width x := Nat.le_ceil _

theorem width_spec (hx : 0 < x) : x ≤ 2^width x := by
  apply (Real.log_le_log_iff hx (by positivity)).mp
  rw [log_pow]
  exact (div_le_iff₀ logTwo).mp (width_ge x)

theorem width_cap (hx : 1 ≤ x) : (2:ℝ)^width x ≤ 2*x := by
  have hp := zero_lt_one.trans_le hx
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_mul (by norm_num) hp.ne']
  have h := mul_le_mul_of_nonneg_right (width_le hx) logTwo.le
  rw [add_mul,one_mul,lg,div_mul_cancel₀ _ logTwo.ne'] at h
  linarith

theorem width_mono (hx : 0 < x) (h : x ≤ y) : width x ≤ width y :=
  Nat.ceil_mono (div_le_div_of_nonneg_right (log_le_log hx h) logTwo.le)

def stretch (x ε : ℝ) := max (log x) (1/ε)
def tolerance (x ε : ℝ) := (4*stretch x ε)⁻¹
def short (x ε : ℝ) := width (4*stretch x ε)
def fresh (x ε : ℝ) := width (4*stretch x ε*x)

theorem stretch_one (x : ℝ) (he : 0 < ε) (hu : ε ≤ 1) : 1 ≤ stretch x ε :=
  le_max_of_le_right ((one_le_div he).mpr hu)

theorem tolerance_pos (x : ℝ) (he : 0 < ε) : 0 < tolerance x ε := by
  unfold tolerance stretch
  positivity

theorem tolerance_le (x : ℝ) (he : 0 < ε) : 4*tolerance x ε ≤ ε := by
  have hh : 0 < stretch x ε := lt_max_of_lt_right (by positivity)
  have hu := (div_le_iff₀ he).mp (le_max_right (log x) (1/ε))
  rw [tolerance,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  unfold stretch
  linarith

theorem toll (hx : 1 ≤ x) (he : 0 < ε) : prob (short x ε) ≤ tolerance x ε ∧
    short x ε ≤ fresh x ε ∧ x ≤ tolerance x ε*2^fresh x ε := by
  have hv : 0 < 4*stretch x ε := mul_pos (by norm_num) (lt_max_of_lt_right (by positivity))
  refine ⟨inv_anti₀ hv (width_spec hv),width_mono hv (le_mul_of_one_le_right hv.le hx),?_⟩
  rw [tolerance,le_inv_mul_iff₀ hv]
  exact width_spec (mul_pos hv (by linarith))

theorem fresh_le (hx : 1 ≤ x) (he : 0 < ε) (hu : ε ≤ 1) :
    (fresh x ε:ℝ) ≤ price x ε+3 := by
  have hs := stretch_one x he hu
  have hp : 0 < stretch x ε := by linarith
  apply (width_le (one_le_mul_of_one_le_of_one_le (by linarith) hx)).trans
  change lg (4*stretch x ε*x)+1 ≤ lg x+lg (stretch x ε)+3
  unfold lg
  rw [log_mul (by positivity) (by linarith),log_mul (by norm_num) hp.ne',
    show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
  exact le_of_eq (by field_simp [logTwo.ne']; ring)

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
