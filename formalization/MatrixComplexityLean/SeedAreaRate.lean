import MatrixComplexityLean.SeedPriceRate

/-! # Taking a ceiling, applying the area cap and retaining subpolynomial factors -/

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

variable {P D Q H X Y Z K G : ℝ} {f g j t : ℕ → ℝ}
variable {p d q k s : ℕ → ℕ}

theorem min_rate (hf : PowerGrowth f x) (hg : PowerGrowth g y) :
    PowerGrowth (fun n => min (f n) (g n)) (min x y) := by
  have ht := (hf.mul hg).div (hf.max hg)
  rw [show x+y-max x y=min x y by grind] at ht
  have he : ∀ᶠ n in atTop, f n * g n / max (f n) (g n) = min (f n) (g n) := by
    filter_upwards [hf.pos,hg.pos] with n hn hm
    rw [div_eq_iff (lt_max_of_lt_left hn).ne']
    rcases le_total (f n) (g n) with h|h
    · rw [min_eq_left h,max_eq_right h]
    rw [min_eq_right h,max_eq_left h,mul_comm]
  exact ht.mono ht (he.mono fun _ e => e.le) (he.mono fun _ e => e.ge)

theorem capped_rate (hf : PowerGrowth f P) (hg : PowerGrowth g D) (hj : PowerGrowth j Q)
    (ht : PowerGrowth t H) :
    PowerGrowth (fun n => reduced (f n) (g n) (j n) (t n))
      (min H (max (D+H/2) (D+H-min P Q))) := by
  have hs : PowerGrowth (fun n => √(t n)) (H/2) := by
    simpa [Real.sqrt_eq_rpow,div_eq_mul_inv] using ht.rpow (1/2)
  exact min_rate ht ((hg.mul hs).max ((hg.mul ht).div (min_rate hf hj)))

abbrev Grows (f : ℕ → ℕ) (x : ℝ) := PowerGrowth (fun n => (f n:ℝ)) x

theorem ceil_rate (hf : PowerGrowth f x) : Grows (fun n => ⌈f n⌉₊) (max 0 x) := by
  have h := (PowerGrowth.const (show (0:ℝ)<1 by norm_num)).max hf
  refine h.mono (h.scale (show (0:ℝ)<2 by norm_num)) ?_ ?_
  · filter_upwards [hf.pos] with n hn
    exact max_le (Nat.one_le_cast.mpr (Nat.ceil_pos.mpr hn)) (Nat.le_ceil _)
  filter_upwards [hf.pos] with n hn
  linarith [Nat.ceil_lt_add_one hn.le,le_max_left (1:ℝ) (f n),le_max_right (1:ℝ) (f n)]

def area (P Q K : ℝ) := max 0 (P+Q-K)

theorem target_rate (hp : Grows p P) (hq : Grows q Q) (hk : Grows k K) :
    Grows (fun n => target (p n) (q n) (k n)) (area P Q K) :=
  ceil_rate ((hp.mul hq).div hk)

end Rates

end Machines

end MatrixComplexity.LimitedRandomness
