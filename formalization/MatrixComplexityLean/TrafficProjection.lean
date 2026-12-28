import MatrixComplexityLean.PrecisionRow
import MatrixComplexityLean.GateStationarity
import MatrixComplexityLean.ExponentialReadout
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Rational exp–log projection on an arbitrary connected open set -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

open PreprocessedAttention
open AttentionPrecision (att mean value)
variable [Field K] [Algebra ℝ K] {U : Set (Data (Inputs n d))} {x₀ : Data (Inputs n d)}
  {A : Chart U K} {D : Derivation ℝ K K} {θ : Scalar (Inputs n d) →ₗ[ℚ] ℝ}
variable [NeZero n]

def delta (i p q : Fin n) (z : Data (Inputs n d)) := score z i p - score z i q

theorem score_on (i j : Fin n) : On (univ : Set (Data (Inputs n d))) (fun x => score x i j) :=
  fun x hx => Finset.analyticAt_fun_sum _ fun u _ =>
    (on_input (qPort i u) x hx).fun_mul (on_input (kPort j u) x hx)

theorem positive (x : Data (Inputs n d)) (i : Fin n) : 0 < ∑ j, Real.exp (score x i j) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem att_on (i : Fin n) : On (univ : Set (Data (Inputs n d))) (fun x => att x i) := by
  intro x hx
  exact (Finset.analyticAt_fun_sum _ (fun j _ =>
    (on_exp (score_on i j) x hx).fun_mul (on_input (vPort j) x hx))).div
    (Finset.analyticAt_fun_sum _ (fun j _ => on_exp (score_on i j) x hx)) (positive x i).ne'

theorem score_same (i : Fin n) (h : Variation A x₀ θ D)
    (hf : Fixed A D (fun x => att x i)) (p q : Fin n) :
    θ (shift U x₀ (fun x => score x i p)) = θ (shift U x₀ (fun x => score x i q)) := by
  let t := fun j => θ (shift U x₀ (fun x => score x i j))
  let f := fun x : Data (Inputs n d) => ∑ j, t j * ((x (vPort j) - att x i) * Real.exp (score x i j))
  have hf' : On univ f := fun x hx =>
    Finset.analyticAt_fun_sum _ fun j _ =>
      analyticAt_const.fun_mul (((on_input (vPort j) x hx).fun_sub (att_on i x hx)).fun_mul
        (on_exp (score_on i j) x hx))
  have he : f =ᶠ[𝓝 x₀] fun _ => 0 := by
    filter_upwards [h.isOpen.mem_nhds h.mem] with x hx
    exact h.normalized_relation hf (fun j x => x (vPort j)) (fun j x => score x i j)
      (fun j => h.coord _) (fun j => Fixed.total (p:=fun u x => x (qPort i u) * x (kPort j u))
        (fun u => (h.coord _).mul (h.coord _))) (fun y _ => by
          simp only [att,mean,value,mul_comm]) x hx
  have hg (p : Fin n) : t p = ∑ j, t j * (1 / (n : ℝ)) := by
    let x : Data (Inputs n d) := fun j => if vPort p = j then 1 else 0
    have hz := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf' (on_const 0)
      isPreconnected_univ (mem_univ x₀) he (mem_univ x)
    have h0 : ∀ j, score x i j = 0 := fun j => by simp [score,x,vPort,qPort]
    have hv : att x i = 1 / (n:ℝ) := by
      simp only [att,mean,h0,Real.exp_zero,one_mul,value]
      simp [x,vPort]
    simp only [f,hv,h0,Real.exp_zero,mul_one,mul_sub,Finset.sum_sub_distrib] at hz
    simpa [x,vPort,mul_ite] using sub_eq_zero.mp hz
  exact (hg p).trans (hg q).symm

/-- Theorem 6.2. A single rational projection works on the entire component,
hence on every germ there, also after restricting the value coordinates. -/
theorem exp_log_span (ho : IsOpen U) (hc : IsPreconnected U)
    (hx : x₀ ∈ U) (P : Source (Inputs n d) s)
    (hr : ∀ x ∈ U, P.toProgram.StandardRegularAt x)
    (i : Fin n) (out : Fin s) (he : ∀ x ∈ U, P.toProgram.eval x out = att x i)
    (p q : Fin n) :
    ∃ a : Fin (expLogTracePorts P).length → ℚ, ∀ x ∈ U, delta i p q x - delta i p q x₀ =
      ∑ j, (a j : ℝ) * (sourceTrace P id j x - sourceTrace P id j x₀) := by
  apply projection_of_mem (sourceTrace P id)
  apply project_of_stationary ho hc hx P hr out
  intro K _ _ A D θ h hs
  unfold delta
  rw [shift_sub,map_sub,sub_eq_zero]
  exact score_same i h (hs.congr ho (fun x hx => he x hx)) p q

end MatrixComplexity.Communication
