import MatrixComplexityLean.SeedJointRecovery

/-! # Summing potentials before differentiating -/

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

omit [Fintype A] [Fintype B] [Fintype C] in
theorem Terms.sum {r : I → ℕ} {T : I → Tri K A B C} (h : ∀ i, Terms (T i) (r i))
    (s : Finset I) : Terms (∑ i ∈ s, T i) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Terms.zero (A:=A) (B:=B) (C:=C) (F:=K) (r:=0))
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih

theorem dp_total (v : A → I → K) (z : I → K) :
    dp (∑ a, v a) z = ∑ a, dp (v a) z := by
  simp only [dp,Finset.sum_apply,Finset.sum_mul]
  exact Finset.sum_comm

def together (E : A → Energy K I) : Energy K I where
  g := ∑ i, (E i).g
  H := ∑ i, (E i).H
  T := ∑ i, (E i).T
  symm x y := by
    rw [LinearMap.sum_apply,LinearMap.sum_apply,dp_total,dp_total]
    exact Finset.sum_congr rfl fun i _ => (E i).symm _ _

theorem together.form (E : A → Energy K I) (x y : I → K) :
    (together E).form x y = ∑ i, (E i).form x y := by
  rw [Energy.form,together,LinearMap.sum_apply,dp_total]; rfl

theorem together.varies {E : A → Energy K I} {δ : Motion K} {x : I → K}
    (h : ∀ i, Varies (E i) δ x) : Varies (together E) δ x := by
  constructor
  · change δ.vec (∑ i, (E i).g) = (∑ i, (E i).H) x
    rw [LinearMap.sum_apply]
    funext j
    rw [Motion.vec_at,Finset.sum_apply,Motion.sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => congrFun (h i).grad j
  · intro v w
    rw [form,form,form,Motion.sum]
    simp only [together,Finset.sum_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (h i).hess v w

theorem motion_basis {D : I → Motion K} {u : I → K}
    (h : ∀ i, (D i).vec u = basisV K i) (x : I → K) :
    (Motion.combine D x).vec u = x := by
  funext j
  change (∑ i, x i * (D i).vec u j) = _
  simp only [h]
  simp [basisV,mul_ite]

theorem motion_zero {D : I → Motion K} {u : J → K}
    (h : ∀ i, (D i).vec u = 0) (x : I → K) :
    (Motion.combine D x).vec u = 0 := by
  funext j
  change (∑ i, x i * (D i).vec u j) = _
  simp only [h]
  simp

end MatrixComplexity.LimitedRandomness
