import MatrixComplexityLean.SeedVarying

/-! # Full and projected prices for arbitrary subpolynomial dimension changes -/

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

theorem rho_rate (hp : 0 ≤ P) (hd : 0 ≤ D) (hq : 0 ≤ Q)
    (hf : PowerGrowth f P) (hg : PowerGrowth g D) (hj : PowerGrowth j Q)
    (ha : ∀ᶠ n in atTop, 1 ≤ f n) (hb : ∀ᶠ n in atTop, 1 ≤ g n)
    (hc : ∀ᶠ n in atTop, 1 ≤ j n) :
    PowerGrowth (fun n => rho (f n) (g n) (j n)) (rankOmega P D Q) := by
  apply of_tendsto (vary hp hd hq (idx_lim hf) (idx_lim hg) (idx_lim hj)
    (idx_ge ha) (idx_ge hb) (idx_ge hc))
  filter_upwards [idx_val hf,idx_val hg,idx_val hj,idx_ge ha,idx_ge hb,idx_ge hc,
    eventually_cast_one_lt] with n hf hg hj ha hb hc hn
  exact (by simpa only [hf,hg,hj] using rho_pow ha hb hc hn.le)

theorem cut_lim (hf : Tendsto f atTop (𝓝 P)) (hj : Tendsto j atTop (𝓝 Q))
    (ht : Tendsto t atTop (𝓝 H)) :
    Tendsto (fun n => LimitedRandomness.cut (f n) (j n) (t n))
      atTop (𝓝 (LimitedRandomness.cut P Q H)) :=
  (ht.sub hj).max (hf.min (ht.div_const 2))

theorem phi_rate (hp : 0 ≤ P) (hd : 0 ≤ D) (hq : 0 ≤ Q) (hh : 0 ≤ H)
    (hf : PowerGrowth f P) (hg : PowerGrowth g D) (hj : PowerGrowth j Q) (ht : PowerGrowth t H)
    (ha : ∀ᶠ n in atTop, 1 ≤ f n) (hb : ∀ᶠ n in atTop, 1 ≤ g n)
    (hc : ∀ᶠ n in atTop, 1 ≤ j n) (he : ∀ᶠ n in atTop, 1 ≤ t n) :
    PowerGrowth (fun n => phi (f n) (g n) (j n) (t n)) (optimum P D Q H) := by
  apply of_tendsto (vary (cut_pos hp hh) hd (cut_pos hq hh)
    (cut_lim (idx_lim hf) (idx_lim hj) (idx_lim ht)) (idx_lim hg)
    (cut_lim (idx_lim hj) (idx_lim hf) (idx_lim ht))
    (((idx_ge ha).and (idx_ge he)).mono fun n h => cut_pos h.1 h.2) (idx_ge hb)
    (((idx_ge hc).and (idx_ge he)).mono fun n h => cut_pos h.1 h.2))
  filter_upwards [idx_val hf,idx_val hg,idx_val hj,idx_val ht,idx_ge ha,idx_ge hb,idx_ge hc,idx_ge he,
    eventually_cast_one_lt] with n hf hg hj ht ha hb hc he hn
  simpa only [hf,hg,hj,ht,optimum] using phi_pow ha hb hc he hn.le

end Rates

end Machines

end MatrixComplexity.LimitedRandomness
