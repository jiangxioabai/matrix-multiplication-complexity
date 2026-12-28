import MatrixComplexityLean.SeedBalance
import MatrixComplexityLean.SeedRealify

/-! # Finite dimension prices, with nonintegral area and inner dimension -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Real DeltaRule.RectangularRankPowerProgram
variable {x' y' z' t g : ℝ}

def rho (x y z : ℝ) := exp (rankOmega (log x) (log y) (log z))
def phi (x y z t : ℝ) := exp (optimum (log x) (log y) (log z) (log t))

theorem rho_pow (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 1 ≤ t) :
    rho (t^x) (t^y) (t^z) = t^rankOmega x y z := by
  have h := zero_lt_one.trans_le ht
  simp only [rho,log_rpow h,mul_comm x (log t),mul_comm y (log t),mul_comm z (log t),
    omega_scale hx hy hz (log_nonneg ht),rpow_def_of_pos h,log_exp]

theorem phi_pow (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hg : 0 ≤ g) (ht : 1 ≤ t) :
    phi (t^x) (t^y) (t^z) (t^g) = t^optimum x y z g := by
  have h := zero_lt_one.trans_le ht
  simp only [phi,log_rpow h,mul_comm x (log t),mul_comm y (log t),mul_comm z (log t),
    mul_comm g (log t),optimum_scale hx hy hz hg (log_nonneg ht),rpow_def_of_pos h,log_exp]

theorem phi_mono (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (ht : 1 ≤ t) (h : t ≤ g) :
    phi x y z t ≤ phi x y z g :=
  exp_le_exp.mpr (optimum_mono (log_nonneg hx) (log_nonneg hy) (log_nonneg hz)
    (log_nonneg (ht.trans h)) (log_le_log (zero_lt_one.trans_le ht) h))

theorem phi_block (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (ht : 1 ≤ t) (h : t ≤ g)
    (hg : g ≤ x*z) (hd : y ≤ y') :
    phi x y' z g ≤ phi x y z t * (g/t) * (y'/y) := by
  have a := zero_lt_one.trans_le ht
  have b := a.trans_le h
  have v := zero_lt_one.trans_le hy
  have w := v.trans_le hd
  have hs := log_le_log b hg
  rw [log_mul (zero_lt_one.trans_le hx).ne' (zero_lt_one.trans_le hz).ne'] at hs
  have hl := optimum_block (log_nonneg hx) (log_nonneg hy) (log_nonneg hz)
    (log_nonneg ht) (log_le_log a h) hs (log_le_log v hd)
  simpa only [phi,exp_add,exp_sub,exp_log a,exp_log b,exp_log v,exp_log w] using exp_le_exp.mpr hl

theorem phi_scale_nat (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (ht : 1 ≤ t) (k : ℕ) :
    phi (x^k) (y^k) (z^k) (t^k) = (phi x y z t)^k := by
  simp only [phi,Real.log_pow,optimum_scale (log_nonneg hx) (log_nonneg hy)
    (log_nonneg hz) (log_nonneg ht) (Nat.cast_nonneg k),exp_nat_mul]

theorem phi_cmp {a b : ℝ} (hy : 1 ≤ y) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : a ≤ x) (hq : b ≤ z) (ht : 1 ≤ t) (hg : t ≤ x*z) {L : ℝ}
    (hl : 1 ≤ L) (hc : t ≤ L*(a*b)) :
    phi x y z t ≤ L*rho a y b := by
  have h1 := zero_lt_one.trans_le ha
  have h2 := zero_lt_one.trans_le hb
  have h3 := one_le_mul_of_one_le_of_one_le ha hb
  have h4 : phi x y z (a*b) ≤ rho a y b := by
    rw [phi,rho,log_mul h1.ne' h2.ne']
    exact exp_le_exp.mpr (balanced (log_nonneg ha) (log_nonneg hy) (log_nonneg hb)
      (log_le_log h1 hp) (log_le_log h2 hq))
  rcases le_total t (a*b) with h|h
  · exact ((phi_mono (ha.trans hp) hy (hb.trans hq) ht h).trans h4).trans
      (le_mul_of_one_le_left (exp_pos _).le hl)
  have he := phi_block (ha.trans hp) hy (hb.trans hq) h3 h hg (le_refl y)
  rw [div_self (zero_lt_one.trans_le hy).ne',mul_one,mul_comm] at he
  exact he.trans (mul_le_mul ((div_le_iff₀ (mul_pos h1 h2)).mpr hc) h4 (exp_pos _).le
    (zero_le_one.trans hl))

theorem Full.lower [RCLike F] [Fintype D] (h : Full F (Fin p) D (Fin q) r)
    (hp : 0 < p) (hd : 0 < Fintype.card D) (hq : 0 < q) :
    rho p (Fintype.card D) q ≤ 4*r := by
  have eq (n : ℕ) (hn : 0 < n) : (2:ℝ) ^ (log ↑n / log 2) = ↑n := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_div_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne',
      exp_log (Nat.cast_pos.mpr hn)]
  have nn (n : ℕ) (hn : 0 < n) : 0 ≤ log ↑n / log 2 :=
    div_nonneg (log_nonneg (by exact_mod_cast hn)) (log_nonneg (by norm_num))
  have he := BatchedTop1.border_finite (nn p hp) (nn _ hd) (nn q hq) (by decide : 1 < 2)
    h.real (by simpa using (eq p hp).le) (by simpa using (eq _ hd).le) (by simpa using (eq q hq).le)
  rw [← rho_pow (nn p hp) (nn _ hd) (nn q hq) (by norm_num : 1 ≤ ((2:ℕ):ℝ))] at he
  simpa only [Nat.cast_ofNat,eq p hp,eq _ hd,eq q hq,Nat.cast_mul] using he

end MatrixComplexity.LimitedRandomness
