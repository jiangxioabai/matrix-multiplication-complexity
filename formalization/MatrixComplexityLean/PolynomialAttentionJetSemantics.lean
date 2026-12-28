import MatrixComplexityLean.AnalyticTaylorHom
import MatrixComplexityLean.PolynomialAttentionJetCircuit

/-!
# Correctness of Taylor simulation on a regular line

Local equality of the output function on the line suffices. In
particular the circuit need not be defined at the other end of it.
-/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention.JetCircuit

open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
open AnalyticTaylor Filter
open scoped Topology

variable {ι : Type*} {f g : ℝ → ℝ} {a b : PowerSeries ℝ}

structure Germ (f : ℝ → ℝ) (a : PowerSeries ℝ) : Prop where
  analytic : AnalyticAt ℝ f 0
  correct : series 0 f = a

theorem Germ.add (hf : Germ f a) (hg : Germ g b) :
    Germ (fun t => f t + g t) (a + b) :=
  ⟨hf.analytic.fun_add hg.analytic, by rw [series_add hf.analytic hg.analytic, hf.correct, hg.correct]⟩

theorem Germ.sub (hf : Germ f a) (hg : Germ g b) :
    Germ (fun t => f t - g t) (a - b) :=
  ⟨hf.analytic.fun_sub hg.analytic, by rw [series_sub hf.analytic hg.analytic, hf.correct, hg.correct]⟩

theorem Germ.mul (hf : Germ f a) (hg : Germ g b) :
    Germ (fun t => f t * g t) (a * b) :=
  ⟨hf.analytic.fun_mul hg.analytic, by rw [series_mul hf.analytic hg.analytic, hf.correct, hg.correct]⟩

theorem Germ.comp (hf : Germ f a) (op : Expansion) (c : ℝ) (hc : f 0 = c)
    (hop : AnalyticAt ℝ op.fn c) :
    Germ (fun t => op.fn (f t)) (expandSeries op c a) := by
  subst c
  refine ⟨hop.comp hf.analytic, ?_⟩
  rw [series_comp hf.analytic hop, hf.correct]
  rfl

def line (b x : ι → ℝ) (t : ℝ) : ι → ℝ := fun i => b i + x i * t

@[simp] theorem line_zero (b x : ι → ℝ) : line b x 0 = b := by funext; simp [line]

theorem line_continuous (b x : ι → ℝ) : Continuous (line b x) := by
  unfold line
  fun_prop

theorem line_germ (b x : ι → ℝ) (i : ι) : Germ (fun t => line b x t i) (affineSeries (b i) (x i)) := by
  have h : AnalyticAt ℝ (fun t : ℝ => t) 0 := analyticAt_id
  refine ⟨analyticAt_const.fun_add (analyticAt_const.fun_mul h), ?_⟩
  unfold line affineSeries
  rw [series_add analyticAt_const (analyticAt_const.fun_mul h), series_const, series_scale _ h, series_id]
  rfl

private theorem div_ne_mul : Binary.div ≠ Binary.mul := by
  intro h
  have h' := congrFun (congrFun (congrArg Binary.value h) (1 : ℝ)) (2 : ℝ)
  norm_num [Binary.div, Binary.mul] at h'

private theorem log_ne_exp : Unary.log ≠ Unary.exp := by
  intro h
  have h' := congrFun (congrArg Unary.value h) (0 : ℝ)
  simp [Unary.log, Unary.exp] at h'

theorem evaluateSeries_germ {n : ℕ} (P : Source ι n) (b x : ι → ℝ)
    (h : P.toProgram.StandardRegularAt b) (i : Fin n) :
    Germ (fun t => P.toProgram.eval (line b x t) i) (evaluateSeries b x P i) := by
  induction P with
  | empty => exact Fin.elim0 i
  | push prev op ih =>
    have hr : prev.toProgram.StandardRegularAt b := h.1
    have hprev := ih hr
    refine Fin.cases ?_ (fun j => hprev j) i
    have hz (j : Fin _) : prev.toProgram.eval (line b x 0) j = prev.toProgram.eval b j := by simp
    cases op with
    | constant c => exact ⟨analyticAt_const, series_const c 0⟩
    | input j => exact line_germ b x j
    | add j k => exact (hprev j).add (hprev k)
    | sub j k => exact (hprev j).sub (hprev k)
    | mul j k => exact (hprev j).mul (hprev k)
    | div j k =>
      have hne : prev.toProgram.eval b k ≠ 0 := (Or.resolve_left h.2 div_ne_mul).2
      have H := (hprev j).mul ((hprev k).comp .reciprocal _ (hz k) (analyticAt_id.inv hne))
      change Germ (fun t => prev.toProgram.eval (line b x t) j / prev.toProgram.eval (line b x t) k) _
      simp only [div_eq_mul_inv]
      exact H
    | exp j => exact (hprev j).comp .exp _ (hz j) analyticAt_rexp
    | log j =>
      have hp : 0 < prev.toProgram.eval b j := (Or.resolve_left h.2 log_ne_exp).2
      exact (hprev j).comp .log _ (hz j) (analyticAt_log hp)

/-- The local-to-global step, for any real polynomial target along any direction. -/
theorem sum_evaluate_local_polynomial {n D : ℕ} (P : Source ι n) (b x : ι → ℝ)
    (h : P.toProgram.StandardRegularAt b) (i : Fin n) (p : Polynomial ℝ) (hd : p.natDegree ≤ D)
    (hlocal : (fun t => P.toProgram.eval (line b x t) i) =ᶠ[𝓝 (0 : ℝ)] fun t => p.eval t) :
    (∑ k, evaluate D b x P i k) = p.eval 1 := by
  apply sum_evaluate_eq_polynomial_at_one D P b x i p hd
  rw [← (evaluateSeries_germ P b x h i).correct, series_congr hlocal, series_polynomial]

end MatrixComplexity.ExactPolynomialAttention.JetCircuit
