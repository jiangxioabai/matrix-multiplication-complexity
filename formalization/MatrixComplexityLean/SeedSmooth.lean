import MatrixComplexityLean.SeedRead
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Analyticity on the regular domain of a path -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

variable [RCLike F] {o : Alphabet F} {T : Type} [Fintype T]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace F E]


structure Smooth (o : Alphabet F) : Prop where
  exp : o.unary → ∀ a, AnalyticAt F o.exponential a
  log : o.unary → ∀ a, o.positive a → AnalyticAt F o.logarithm a
  exp' : o.unary → ∀ a, HasDerivAt o.exponential (o.exponential a) a
  log' : o.unary → ∀ a, o.positive a → HasDerivAt o.logarithm a⁻¹ a
  good : o.unary → ∀ a, o.positive a → ∀ᶠ b in 𝓝 a,
    o.positive b ∧ o.exponential (o.logarithm b) = b ∧ b ≠ 0

theorem real_smooth : Smooth realOps where
  exp := fun _ _ => analyticAt_rexp
  log := fun _ _ => analyticAt_log
  exp' := fun _ _ => Real.hasDerivAt_exp _
  log' := fun _ _ h => Real.hasDerivAt_log (ne_of_gt h)
  good := fun _ _ h => (eventually_gt_nhds h).mono fun _ e => ⟨e,Real.exp_log e,e.ne'⟩

theorem complex_smooth : Smooth complexOps :=
  ⟨fun h => False.elim h,fun h => False.elim h,fun h => False.elim h,fun h => False.elim h,
    fun h => False.elim h⟩

theorem Row.analytic (r : Row F X) {z : E} {f : E → X → F}
    (h : ∀ i, r.wt i ≠ 0 → AnalyticAt F (fun y => f y i) z) :
    AnalyticAt F (fun y => r.app (RingHom.id F) (f y)) z := by
  change AnalyticAt F (fun y => r.bias + ∑ i, r.wt i * f y i) z
  refine analyticAt_const.fun_add (Finset.analyticAt_fun_sum _ fun i _ => ?_)
  by_cases e : r.wt i = 0
  · simp only [e,zero_mul]; exact analyticAt_const
  exact analyticAt_const.fun_mul (h i e)

theorem Smooth.gate {z : E} {a b : E → F} {g : Op} (hs : Smooth o)
    (ha : AnalyticAt F a z) (hb : AnalyticAt F b z)
    (h : g.valid o (a z) (b z)) :
    AnalyticAt F (fun x => g.act o (a x) (b x)) z ∧
    ∀ᶠ x in 𝓝 z, g.valid o (a x) (b x) := by
  cases g
  · exact ⟨ha.fun_mul hb,Eventually.of_forall fun _ => trivial⟩
  · exact ⟨ha.fun_div hb h,hb.continuousAt.eventually_ne h⟩
  · exact ⟨(hs.exp h _).fun_comp ha,Eventually.of_forall fun _ => h⟩
  · exact ⟨(hs.log h.1 _ h.2.1).fun_comp ha,
      (ha.continuousAt.eventually (hs.good h.1 _ h.2.1)).mono fun _ e => ⟨h.1,e⟩⟩

theorem analytic_proj (i : X) (x : X → F) : AnalyticAt F (fun y : X → F => y i) x :=
  (ContinuousLinearMap.proj i : (X → F) →L[F] F).analyticAt _

namespace Straight
variable {S : Straight F I T m} {x : I → F}

theorem valid.analytic (h : S.valid (RingHom.id F) o x) (hs : Smooth o) (i : Reg I m) :
    AnalyticAt F (fun z => S.run (RingHom.id F) o z i) x := by
  induction i using S.byRow with
  | hi a => exact analytic_proj a _
  | hg j hl hr =>
    simp_rw [S.out]
    exact (hs.gate ((S.gate j).left.analytic hl) ((S.gate j).right.analytic hr) (h j)).1

theorem valid.eventually (h : S.valid (RingHom.id F) o x) (hs : Smooth o) :
    ∀ᶠ z in 𝓝 x, S.valid (RingHom.id F) o z := by
  apply eventually_all.mpr
  intro i
  exact (hs.gate ((S.gate i).left.analytic (fun j _ => h.analytic hs j))
    ((S.gate i).right.analytic (fun j _ => h.analytic hs j)) (h i)).2

theorem valid.res (h : S.valid (RingHom.id F) o x) (hs : Smooth o) (i : T) :
    AnalyticAt F (fun z => S.res (RingHom.id F) o z i) x :=
  (S.test i).analytic (fun j _ => h.analytic hs j)

end Straight

end MatrixComplexity.LimitedRandomness
