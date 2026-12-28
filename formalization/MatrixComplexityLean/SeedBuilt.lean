import MatrixComplexityLean.SeedUpgrade

/-! # Polynomial arcs with a fixed finite coefficient set -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Arcs
open Asymptotics
variable [Fintype I] [Fintype J]

/-- A curve built solely by monomials, addition and reparametrization.
Its coefficients use just the prescribed directions and integers. -/
inductive Built (y : I → J → ℝ) : (ℝ → J → ℝ) → Prop
  | zero : Built y 0
  | shift {e : ℝ → J → ℝ} (old : Built y e) (i : I) (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) :
      Built y (fun t => e (t^b) + ((c:ℝ)*t^a) • y i)

variable {y : I → J → ℝ} {e : ℝ → J → ℝ} {f : (J → ℝ) → ℝ}

theorem Built.origin (h : Built y e) : e 0 = 0 := by
  induction h with
  | zero => rfl
  | shift h i a b c ha hb ih => simp [zero_pow ha.ne',zero_pow hb.ne',ih]

def testSlope (f : (J → ℝ) → ℝ) (v z : J → ℝ) := fderiv ℝ f z v

def extend (e : ℝ → J → ℝ) (v : J → ℝ) (z : Plane) := e z.1 + z.2 • v

@[simp] theorem extend_first (e : ℝ → J → ℝ) (v : J → ℝ) (t : ℝ) :
    extend e v (t,0)=e t := by simp [extend]


theorem Built.analytic (h : Built y e) : AnalyticAt ℝ e 0 := by
  induction h with
  | zero => exact analyticAt_const
  | shift h i a b c ha hb ih =>
    exact (ih.fun_comp_of_eq (analyticAt_id.fun_pow b) (zero_pow hb.ne')).fun_add
      ((analyticAt_const.fun_mul (analyticAt_id.fun_pow a)).fun_smul analyticAt_const)

theorem Built.extended (h : Built y e) (v : J → ℝ) : AnalyticAt ℝ (extend e v) 0 :=
  (h.analytic.fun_comp_of_eq analyticAt_fst rfl).fun_add (analyticAt_snd.fun_smul analyticAt_const)

theorem Built.start (h : Built y e) (v : J → ℝ) : extend e v 0 = 0 := by
  change extend e v (0,0) = 0
  rw [extend_first,h.origin]

theorem Built.slope (h : Built y e) (hf : AnalyticAt ℝ f 0) (v w : J → ℝ) :
    AnalyticAt ℝ (fun z => testSlope f w (extend e v z)) 0 :=
  ((ContinuousLinearMap.apply ℝ ℝ w).analyticAt _).fun_comp
    (hf.fderiv.fun_comp_of_eq (h.extended v) (h.start v))

theorem deriv_shift (v w : J → ℝ) (t : ℝ) :
    HasDerivAt (fun s => v+s • w) w t := by
  simpa using ((hasDerivAt_id' t).smul_const w).const_add v

theorem Built.partial_test (h : Built y e) (hf : AnalyticAt ℝ f 0) (v : J → ℝ) :
    Partial (fun z => f (extend e v z)) (fun z => testSlope f v (extend e v z)) := by
  have ht : Tendsto (extend e v) (𝓝 0) (𝓝 0) :=
    h.start v ▸ (h.extended v).continuousAt.tendsto
  filter_upwards [ht.eventually hf.eventually_analyticAt] with z hz
  exact hz.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _
    (deriv_shift (e z.1) v z.2) rfl

end Arcs

end MatrixComplexity.LimitedRandomness
