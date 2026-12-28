import MatrixComplexityLean.SeedImplicit

/-! # Gradient and multipliers of the squared equality residuals -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Implicit
variable {T : Type} [Fintype T] (S : Implicit K I X J T)
variable (res : T → K)

def grad := adj S.testGradient res
def lag := -adj (S.R.comp S.V) res

theorem grad_spec (a : I → K) : dp (S.grad res) a = dp res (S.R (S.U a)) := by
  rw [grad,dp_comm,← adj_spec,dp_comm]; rfl

theorem lag_spec (b : J → K) : dp (S.lag res) b = -dp res (S.R (S.V b)) := by
  rw [lag,dp_comm,show ∀ (u v : J → K), dp u (-v) = -dp u v by
    intro u v; simp [dp,Finset.sum_neg_distrib],← adj_spec,dp_comm]
  rfl

theorem multiplier (x : X → K) :
    dp (S.grad res) (S.P x) = dp res (S.R x) + dp (S.lag res) (S.A x) := by
  rw [grad_spec,lag_spec,← sub_eq_add_neg,eq_sub_iff_add_eq,← dp_plus,← map_add,S.decompose]

def form (a b : X → K) :=
  dp (S.R a) (S.R b) + dp (S.lag res) (S.second a b)

theorem form_swap (a b : X → K) : S.form res a b = S.form res b a := by
  unfold form
  rw [S.second_flip,dp_comm (S.R a)]

def rowForm (a : X → K) := adj S.R (S.R a) + adj (S.slice2 a) (S.lag res)
theorem rowForm_spec (a b : X → K) : dp (S.rowForm res a) b = S.form res a b := by
  rw [rowForm,dp_add,dp_comm _ b,dp_comm _ b,← adj_spec,← adj_spec,dp_comm (S.R b),
    dp_comm (S.slice2 a b)]
  rfl


theorem form_sub (a b c : X → K) :
    S.form res a (b-c) = S.form res a b - S.form res a c := by
  rw [← rowForm_spec,dp_diff,rowForm_spec,rowForm_spec]

def hess : MapV K I I where
  toFun a := adj S.U (S.rowForm res (S.U a))
  map_add' a b := by
    apply ext_dp
    intro c
    rw [dp_add,map_add]
    have e (x : X → K) : dp (adj S.U (S.rowForm res x)) c = dp (S.rowForm res (S.U c)) x := by
      rw [dp_comm,← adj_spec,dp_comm,rowForm_spec,rowForm_spec,form_swap]
    rw [e,e,e,dp_plus]
  map_smul' t a := by
    apply ext_dp
    intro c
    rw [RingHom.id_apply,dp_scale,map_smul]
    have e (x : X → K) : dp (adj S.U (S.rowForm res x)) c = dp (S.rowForm res (S.U c)) x := by
      rw [dp_comm,← adj_spec,dp_comm,rowForm_spec,rowForm_spec,form_swap]
    rw [e,e,dp_scalar]

theorem hess_spec (a b : I → K) : dp (S.hess res a) b = S.form res (S.U a) (S.U b) := by
  change dp (adj S.U _) b = _
  rw [dp_comm,← adj_spec,dp_comm,rowForm_spec]

theorem hess_swap (a b : I → K) : dp (S.hess res a) b = dp (S.hess res b) a := by
  rw [hess_spec,hess_spec,form_swap]

variable {S res} {δ : Motion K} {v : I → K}

theorem Along.multiplier (h : S.Along δ v res) (z : X → K) :
    dp (δ.vec (S.grad res)) (S.P z) =
      S.form res (S.U v) z + dp (δ.vec (S.lag res)) (S.A z) := by
  have e := congrArg (fun c => δ c) (S.multiplier res z)
  simp only [Motion.add,Motion.dot,h.inputs,h.errors,h.jac,h.tests,dp_plus] at e
  unfold form
  linear_combination e - S.multiplier res (δ.vec z)

theorem Along.grad (h : S.Along δ v res) : δ.vec (S.grad res) = S.hess res v := by
  apply ext_dp
  intro a
  simpa only [S.pu,S.au,dp_nil,add_zero,hess_spec] using h.multiplier (S.U a)

theorem Along.lag (h : S.Along δ v res) (b : J → K) :
    dp (δ.vec (S.lag res)) b = -S.form res (S.U v) (S.V b) := by
  have he := h.multiplier (S.V b)
  rw [S.pv,S.av,dp_nil] at he
  exact eq_neg_of_add_eq_zero_right he.symm

end Implicit

end MatrixComplexity.LimitedRandomness
