import MatrixComplexityLean.SeedGradient

/-! # The third derivative tensor of the equality potential -/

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

def multiplierChange (a : I → K) := -adj S.V (S.rowForm res (S.U a))
theorem change_spec (a : I → K) (z : J → K) :
    dp (S.multiplierChange res a) z = -S.form res (S.U a) (S.V z) := by
  rw [multiplierChange,show ∀ u v : J → K, dp (-u) v = -dp u v by
    intro u v; simp [dp,Finset.sum_neg_distrib],dp_comm,← adj_spec,dp_comm,rowForm_spec]

def extra (v : I → K) (x y : X → K) :=
  ∑ j, (S.lag res j * S.slope v j) * S.second x y j

def third (a b c : I → K) :=
  dp (S.multiplierChange res a) (S.secondLift b c) +
  dp (S.multiplierChange res b) (S.secondLift a c) +
  dp (S.multiplierChange res c) (S.secondLift a b) +
  S.extra res a (S.U b) (S.U c)

theorem third_rank [CharZero K] :
    Terms (S.third res) (4*size J) := by
  let f (j : J) (x : I → K) := S.L (S.U x) j
  let g (j : J) (x : I → K) := S.B (S.U x) j
  let h (j : J) (x : I → K) := S.multiplierChange res x j
  let e (j : J) (x : I → K) := S.lag res j * S.slope x j
  have he (j : J) : e j = 0 ∨ ∃ c : K, f j = g j ∧ e j = c • f j := by
    rcases S.same j with h0|h0
    · left; funext; simp [e,slope,h0]
    · refine Or.inr ⟨S.lag res j * S.unary j,funext fun x => h0 _,?_⟩
      funext; simp [e,slope,f,mul_assoc]
  have hh := Terms.total _ (fun j => local_rank (f j) (g j) (h j) (e j) (S.coeff j) (he j))
  rw [mul_comm]
  convert hh using 1
  funext a b c
  simp only [third,extra,dp,secondLift,second,f,g,h,e,quadratic,Finset.sum_add_distrib]

variable {S res} {δ : Motion K} {v : I → K}

theorem Along.form (h : S.Along δ v res) (x y : X → K) :
    δ (S.form res x y) = S.form res (δ.vec x) y + S.form res x (δ.vec y) +
      dp (S.multiplierChange res v) (S.second x y) + S.extra res v x y := by
  have he : dp (S.lag res) (δ.vec (S.second x y)) =
      dp (S.lag res) (S.second (δ.vec x) y) + dp (S.lag res) (S.second x (δ.vec y)) +
      S.extra res v x y := by
    simp only [dp,Motion.vec_at,h.curve,extra,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [Implicit.form,Motion.add,Motion.dot,h.tests,h.lag,change_spec,he]
  ring

theorem Along.hess (h : S.Along δ v res) (a b : I → K) :
    δ (dp (S.hess res a) b) =
      S.third res v a b + dp (S.hess res (δ.vec a)) b + dp (S.hess res a) (δ.vec b) := by
  rw [hess_spec,h.form,h.tangent,h.tangent,Implicit.form_swap _ _ (_-_),
    form_sub,form_sub,Implicit.form_swap _ _ (S.U b),hess_spec,hess_spec]
  unfold third secondLift
  simp only [change_spec]
  ring

end Implicit

end MatrixComplexity.LimitedRandomness
