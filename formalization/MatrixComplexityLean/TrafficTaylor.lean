import MatrixComplexityLean.TrafficPhase
import MatrixComplexityLean.PolynomialAttentionJetSemantics

/-! # Coefficients through order three of an analytic gate -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

open AnalyticTaylor
abbrev Curve := ℝ → ℝ
variable {f g : Curve}

def term (n : ℕ) (f : Curve) := PowerSeries.coeff n (series 0 f)

@[simp] theorem term_zero (f : Curve) : term 0 f = f 0 := coeff_zero_series _ _

theorem term_one (f : Curve) : term 1 f = deriv f 0 := by
  rw [term,coeff_succ_series,coeff_zero_series,dslope_same]

theorem term_add (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    term n (fun t => f t + g t) = term n f + term n g := by
  unfold term
  rw [series_add hf hg,map_add]

theorem term_sub (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    term n (fun t => f t - g t) = term n f - term n g := by
  unfold term
  rw [series_sub hf hg,map_sub]

theorem term_mul (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    term n (fun t => f t * g t) = ∑ i ∈ Finset.range (n+1), term i f * term (n-i) g := by
  unfold term
  rw [series_mul hf hg,PowerSeries.coeff_mul,Finset.Nat.antidiagonal_eq_map,Finset.sum_map]
  rfl

theorem convolve (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    term 1 (fun t => f t*g t) = f 0*term 1 g + term 1 f*g 0 ∧
    term 2 (fun t => f t*g t) = f 0*term 2 g + term 1 f*term 1 g + term 2 f*g 0 ∧
    term 3 (fun t => f t*g t) = f 0*term 3 g + term 1 f*term 2 g +
      term 2 f*term 1 g + term 3 f*g 0 := by
  norm_num [term_mul hf hg,Finset.sum_range_succ]

theorem unfold_gate (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g (f 0)) (n : ℕ) :
    term (n+1) (fun t => g (f t)) =
      ∑ i ∈ Finset.range (n+1), term (i+1) f *
        term (n-i) (fun t => dslope g (f 0) (f t)) := by
  have h : (fun t => g (f t)) = fun t =>
      g (f 0) + (f t-f 0)*dslope g (f 0) (f t) := by
    funext t
    by_cases he : f t = f 0
    · simp [he]
    · rw [dslope_of_ne _ he,slope,vsub_eq_sub,smul_eq_mul]
      field_simp
      <;> ring
  have hk : AnalyticAt ℝ (fun t => dslope g (f 0) (f t)) 0 := (analytic_dslope hg).comp hf
  rw [h,term_add analyticAt_const ((hf.fun_sub analyticAt_const).fun_mul hk),
    term_mul (hf.fun_sub analyticAt_const) hk,Finset.sum_range_succ']
  simp only [term_sub hf analyticAt_const,term_zero,sub_self,zero_mul,add_zero,
    Nat.succ_sub_succ_eq_sub]
  simp [term,PowerSeries.coeff_C]

def slope₁ (f : Curve) (x : ℝ) := dslope f x x
def slope₂ (f : Curve) (x : ℝ) := slope₁ (dslope f x) x
def slope₃ (f : Curve) (x : ℝ) := slope₂ (dslope f x) x

theorem chain (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g (f 0)) :
    term 1 (fun t => g (f t)) = slope₁ g (f 0)*term 1 f ∧
    term 2 (fun t => g (f t)) = slope₁ g (f 0)*term 2 f + slope₂ g (f 0)*term 1 f^2 ∧
    term 3 (fun t => g (f t)) = slope₁ g (f 0)*term 3 f +
      2*slope₂ g (f 0)*term 1 f*term 2 f + slope₃ g (f 0)*term 1 f^3 := by
  have h := analytic_dslope hg
  have k := analytic_dslope h
  rw [unfold_gate hf hg 0,unfold_gate hf hg 1,unfold_gate hf hg 2]
  norm_num [Finset.sum_range_succ]
  rw [unfold_gate hf h 0,unfold_gate hf h 1]
  norm_num [Finset.sum_range_succ]
  rw [unfold_gate hf k 0]
  norm_num [Finset.sum_range_succ,slope₁,slope₂,slope₃]
  <;> repeat' constructor
  all_goals ring

end MatrixComplexity.Communication
