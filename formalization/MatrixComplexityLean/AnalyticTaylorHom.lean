import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Analytic germs and formal power series

The map is defined by iterated divided differences, so a coefficient only
depends on a germ. The multiplicative and composition laws below follow
from the first divided difference, including at critical points of the
inner function. No convergence premise on a simulated circuit is needed.
-/

noncomputable section

namespace MatrixComplexity.AnalyticTaylor

open Filter PowerSeries
open scoped Topology

variable {x : ℝ} {f g : ℝ → ℝ}

def series (x : ℝ) (f : ℝ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => ((Function.swap dslope x)^[n] f) x

@[simp] theorem coeff_zero_series (x : ℝ) (f : ℝ → ℝ) :
    coeff 0 (series x f) = f x := by simp [series]

@[simp] theorem constant_series (x : ℝ) (f : ℝ → ℝ) :
    constantCoeff (series x f) = f x := by
  rw [← coeff_zero_eq_constantCoeff, coeff_zero_series]

theorem coeff_succ_series (x : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    coeff (n+1) (series x f) = coeff n (series x (dslope f x)) := by
  simp only [series, coeff_mk, Function.iterate_succ_apply, Function.swap]

theorem split_series (x : ℝ) (f : ℝ → ℝ) :
    series x f = C (f x) + X * series x (dslope f x) := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n => rw [map_add, coeff_C, coeff_succ_X_mul, coeff_succ_series, if_neg (Nat.succ_ne_zero _), zero_add]

theorem analytic_dslope (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (dslope f x) x := by
  obtain ⟨_, h⟩ := hf
  exact ⟨_, h.has_fpower_series_dslope_fslope⟩

private theorem dslope_congr (h : f =ᶠ[𝓝 x] g) :
    dslope f x =ᶠ[𝓝 x] dslope g x := by
  filter_upwards [h] with y hy
  by_cases e : y = x
  · rw [e, dslope_same, dslope_same, h.deriv_eq]
  · simp [dslope_of_ne _ e, slope, hy, h.eq_of_nhds]

theorem series_congr (h : f =ᶠ[𝓝 x] g) : series x f = series x g := by
  ext n
  induction n generalizing f g with
  | zero => simpa using h.eq_of_nhds
  | succ n ih => rw [coeff_succ_series, coeff_succ_series, ih (dslope_congr h)]

private theorem dslope_const' (a x : ℝ) : dslope (fun _ => a) x = fun _ => 0 := by
  funext y
  by_cases e : y = x
  · simp [e, dslope_same]
  · simp [dslope_of_ne _ e, slope]

@[simp] theorem series_const (a x : ℝ) : series x (fun _ => a) = C a := by
  ext n
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [coeff_succ_series, dslope_const', ih, map_zero, map_zero, coeff_C, if_neg (Nat.succ_ne_zero _)]

@[simp] theorem series_id : series 0 (fun t => t) = X := by
  have h : dslope (fun t : ℝ => t) 0 = fun _ => 1 := by
    funext y
    by_cases e : y = 0
    · simp [e, dslope_same]
    · simp [dslope_of_ne _ e, slope, e]
  rw [split_series, h, series_const, map_zero, map_one, mul_one, zero_add]

private theorem dslope_sum (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    dslope (fun t => f t + g t) x = fun t => dslope f x t + dslope g x t := by
  funext y
  by_cases e : y = x
  · simp only [e, dslope_same, deriv_fun_add hf.differentiableAt hg.differentiableAt]
  · simp only [dslope_of_ne _ e, slope, vsub_eq_sub, smul_eq_mul]
    ring

theorem series_add (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    series x (fun t => f t + g t) = series x f + series x g := by
  ext n
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    rw [coeff_succ_series, dslope_sum hf hg, ih (analytic_dslope hf) (analytic_dslope hg),
      map_add, map_add, coeff_succ_series, coeff_succ_series]

private theorem dslope_scale (a : ℝ) (hf : AnalyticAt ℝ f x) :
    dslope (fun t => a * f t) x = fun t => a * dslope f x t := by
  funext y
  by_cases e : y = x
  · simp only [e, dslope_same, deriv_const_mul _ hf.differentiableAt]
  · simp only [dslope_of_ne _ e, slope, vsub_eq_sub, smul_eq_mul]
    ring

theorem series_scale (a : ℝ) (hf : AnalyticAt ℝ f x) :
    series x (fun t => a * f t) = C a * series x f := by
  ext n
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [coeff_succ_series, dslope_scale a hf, ih (analytic_dslope hf), coeff_C_mul, coeff_C_mul,
      coeff_succ_series]

theorem series_sub (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    series x (fun t => f t - g t) = series x f - series x g := by
  have h : (fun t => f t - g t) = (fun t => f t + (-1) * g t) := by funext t; ring
  rw [h, series_add hf (analyticAt_const.fun_mul hg), series_scale _ hg]
  simp [sub_eq_add_neg]

private theorem dslope_product (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    dslope (fun t => f t * g t) x =
      fun t => dslope f x t * g t + f x * dslope g x t := by
  funext y
  by_cases e : y = x
  · simp only [e, dslope_same, deriv_fun_mul hf.differentiableAt hg.differentiableAt]
  · simp only [dslope_of_ne _ e, slope, vsub_eq_sub, smul_eq_mul]
    ring

theorem series_mul (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    series x (fun t => f t * g t) = series x f * series x g := by
  ext n
  induction n generalizing f with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n ih =>
    rw [coeff_succ_series, dslope_product hf hg,
      series_add ((analytic_dslope hf).fun_mul hg) (analyticAt_const.fun_mul (analytic_dslope hg)),
      series_scale _ (analytic_dslope hg), map_add, ih (analytic_dslope hf), coeff_C_mul]
    conv_rhs => rw [split_series x f, add_mul, mul_assoc, map_add, coeff_C_mul, coeff_succ_series,
      coeff_succ_X_mul]
    exact add_comm _ _

private theorem dslope_chain (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g (f x)) :
    dslope (fun t => g (f t)) x = fun t => dslope f x t * dslope g (f x) (f t) := by
  funext y
  by_cases e : y = x
  · simp only [e, dslope_same]
    exact ((hg.differentiableAt.hasDerivAt.comp x hf.differentiableAt.hasDerivAt).deriv).trans (mul_comm _ _)
  · apply mul_left_cancel₀ (sub_ne_zero.mpr e)
    rw [← mul_assoc]
    simp only [← smul_eq_mul, sub_smul_dslope]

theorem series_comp (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g (f x)) :
    series x (fun t => g (f t)) = (series (f x) g).subst (series x f - C (f x)) := by
  let h := series x f - C (f x)
  have hz : constantCoeff h = 0 := by simp [h]
  have hs := HasSubst.of_constantCoeff_zero' hz
  have e : h = X * series x (dslope f x) := by
    unfold h
    rw [split_series, add_sub_cancel_left]
  change series x _ = (series _ _).subst h
  have split (k : ℝ → ℝ) : (series (f x) k).subst h =
      C (k (f x)) + X * (series x (dslope f x) * (series (f x) (dslope k (f x))).subst h) := by
    rw [split_series, subst_add hs, subst_mul hs, subst_X hs, subst_C]
    change C (k (f x)) + h * _ = _
    conv_lhs => arg 2; arg 1; rw [e]
    rw [mul_assoc]
  ext n
  induction n using Nat.strong_induction_on generalizing g with
  | h m ih =>
   cases m with
   | zero => rw [split g]; simp [coeff_zero_eq_constantCoeff]
   | succ n =>
    rw [split g, map_add, coeff_C, if_neg (Nat.succ_ne_zero _), zero_add, coeff_succ_X_mul,
      coeff_succ_series, dslope_chain hf hg,
      series_mul (g := fun t => dslope g (f x) (f t)) (analytic_dslope hf) ((analytic_dslope hg).comp hf)]
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    have hsum := Finset.mem_antidiagonal.mp hij
    congr 1
    exact ih ij.2 (by omega) (analytic_dslope hg)

theorem series_pow (hf : AnalyticAt ℝ f x) (k : ℕ) :
    series x (fun t => f t ^ k) = series x f ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    rw [series_mul (f := fun t => f t ^ k) (hf.pow k) hf, ih]

theorem analytic_polynomial (p : Polynomial ℝ) (x : ℝ) :
    AnalyticAt ℝ (fun t => p.eval t) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.fun_add hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact analyticAt_const.fun_mul (analyticAt_id.pow n)

theorem series_polynomial (p : Polynomial ℝ) :
    series 0 (fun t => p.eval t) = (p : PowerSeries ℝ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, Polynomial.coe_add]
    rw [series_add (analytic_polynomial p _) (analytic_polynomial q _), hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [series_scale (f := fun t => t ^ n) a (analyticAt_id.pow n), series_pow (f := fun t => t) analyticAt_id]
    simp [id, series_id]

end MatrixComplexity.AnalyticTaylor
