import MatrixComplexityLean.TrafficProducts

/-! # Four signed keys isolate a cubic coefficient -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

variable {f g : Curve} {c : ℝ}

structure Third (f : Curve) (c : ℝ) : Prop where
  analytic : AnalyticAt ℝ f 0
  val : f 0 = 0
  one : term 1 f = 0
  two : term 2 f = 0
  coeff : term 3 f = c

theorem Third.scale (h : Third f c) (a : ℝ) : Third (fun t => a * f t) (a*c) := by
  obtain ⟨e1,e2,e3⟩ := convolve (f:=fun _ => a) analyticAt_const h.analytic
  have e : term 1 (fun _ => a) = 0 := by simp [term,PowerSeries.coeff_C]
  exact ⟨analyticAt_const.fun_mul h.analytic,by simp [h.val],by simp [e1,h.one,h.val],
    by simp [e2,h.two,h.one,h.val],by simp [e3,h.coeff,h.one,h.two,h.val]⟩

theorem Third.sum [Fintype I] {f : I → Curve} {c : I → ℝ} (h : ∀ i, Third (f i) (c i)) :
    Third (fun t => ∑ i, f i t) (∑ i, c i) := by
  suffices ∀ S : Finset I, Third (fun t => ∑ i ∈ S, f i t) (∑ i ∈ S, c i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp; exact ⟨analyticAt_const,rfl,by simp [term],by simp [term],by simp [term]⟩
  | @insert i S hi ih =>
    have e := h i
    simp only [Finset.sum_insert hi]
    refine ⟨e.analytic.fun_add ih.analytic,by simpa [e.val] using ih.val,?_,?_,?_⟩
    · rw [term_add e.analytic ih.analytic,e.one,ih.one,zero_add]
    · rw [term_add e.analytic ih.analytic,e.two,ih.two,zero_add]
    · rw [term_add e.analytic ih.analytic,e.coeff,ih.coeff]

theorem Third.cancel (h : Third (fun t => f t * g t) c) (hf : AnalyticAt ℝ f 0)
    (hg : AnalyticAt ℝ g 0) (hn : f 0 ≠ 0) : f 0 * term 3 g = c := by
  have a := h.val
  have b := h.one
  have d := h.two
  have e := h.coeff
  obtain ⟨e1,e2,e3⟩ := convolve hf hg
  have h0 : g 0 = 0 := (mul_eq_zero.mp a).resolve_left hn
  rw [e1,h0,mul_zero,add_zero] at b
  have h1 := (mul_eq_zero.mp b).resolve_left hn
  rw [e2,h0,h1,mul_zero,mul_zero,add_zero,add_zero] at d
  have h2 := (mul_eq_zero.mp d).resolve_left hn
  simpa [e3,h0,h1,h2] using e

def oddPart (a : ℝ) := Real.exp a - Real.exp (-a)

theorem odd_at : AnalyticAt ℝ oddPart 0 :=
  analyticAt_rexp.fun_sub (analyticAt_rexp.comp (analyticAt_id.neg))

theorem odd_linear : slope₁ oddPart 0 = 2 := by
  have h : HasDerivAt oddPart (Real.exp 0 - Real.exp (-0) * (-1)) 0 :=
    (Real.hasDerivAt_exp 0).sub (hasDerivAt_id' (0:ℝ)).neg.exp
  rw [slope₁,dslope_same,h.deriv]
  norm_num

theorem third_odd (a b : ℝ) :
    Third (fun t => oddPart (t*a) * oddPart (t*(t*b))) (4*a*b) := by
  let f : Curve := fun t => t*a
  let g : Curve := fun t => t*(t*b)
  have hf : AnalyticAt ℝ f 0 := analyticAt_id.fun_mul analyticAt_const
  have hb : AnalyticAt ℝ (fun t : ℝ => t*b) 0 := analyticAt_id.fun_mul analyticAt_const
  have hg : AnalyticAt ℝ g 0 := analyticAt_id.fun_mul hb
  have f0 : f 0 = 0 := zero_mul _
  have g0 : g 0 = 0 := zero_mul _
  have fa : term 1 f = a := by rw [term_one,((hasDerivAt_id' _).mul_const a).deriv,one_mul]
  have ga : term 1 g = 0 := by
    rw [term_one]
    exact (((hasDerivAt_id' (0:ℝ)).mul ((hasDerivAt_id' _).mul_const b)).deriv).trans (by ring)
  have gb : term 2 g = b := by
    have hi : term 1 id = 1 := by simp [term_one]
    have hh : term 1 (fun t => t*b) = b := by
      rw [term_one,((hasDerivAt_id' _).mul_const b).deriv,one_mul]
    simpa [hi,hh] using (convolve analyticAt_id hb).2.1
  have ha := chain hf (g:=oddPart) (f0.symm ▸ odd_at)
  have hd := chain hg (g:=oddPart) (g0.symm ▸ odd_at)
  have hf' : AnalyticAt ℝ (fun t => oddPart (f t)) 0 := (show AnalyticAt ℝ oddPart (f 0)
    by rw [f0];exact odd_at).comp hf
  have hg' : AnalyticAt ℝ (fun t => oddPart (g t)) 0 := (show AnalyticAt ℝ oddPart (g 0)
    by rw [g0];exact odd_at).comp hg
  have hz : oddPart 0 = 0 := by simp [oddPart]
  obtain ⟨e1,e2,e3⟩ := convolve hf' hg'
  refine ⟨hf'.fun_mul hg',by simp [hz],?_,?_,?_⟩
  · rw [e1,f0,g0,hz,zero_mul,mul_zero,zero_add]
  · rw [e2,hd.1,ga,f0,g0,hz];ring
  · rw [e3,hd.2.1,ha.1,hd.1,fa,ga,gb,f0,g0,hz,odd_linear];ring

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem third_signed (r a b : ℝ) :
    Third (fun t => ∑ σ : Bool, ∑ τ : Bool,
      Real.exp (r + sign σ*(t*a) + sign τ*(t*(t*b))) * (sign σ * sign τ))
      (Real.exp r * (4*a*b)) := by
  convert (third_odd a b).scale (Real.exp r) using 1
  funext t
  simp [Fintype.sum_bool,Real.exp_add,sign,oddPart]
  <;> ring

end MatrixComplexity.Communication
