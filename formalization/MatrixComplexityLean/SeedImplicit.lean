import MatrixComplexityLean.SeedMotion
import MatrixComplexityLean.SeedPolarization

/-! # Implicit differentiation of an acyclic evaluation with shared registers -/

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

/-- I are input coordinates, X are all variables, J are the nonlinear
equations, T the equality tests. P reads the inputs and A is the
Jacobian of the equations. Both tangential and vertical lifts come from
the same inverse. The rows l and r are the two linear gate factors. -/
structure Implicit (K I X J T : Type) [Field K] where
  P : MapV K X I
  A : MapV K X J
  U : MapV K I X
  V : MapV K J X
  R : MapV K X T
  L : MapV K X J
  B : MapV K X J
  coeff : J → K
  unary : J → K
  same : ∀ j, unary j = 0 ∨ ∀ x, L x j = B x j
  pu : ∀ a, P (U a) = a
  au : ∀ a, A (U a) = 0
  pv : ∀ b, P (V b) = 0
  av : ∀ b, A (V b) = b
  decompose : ∀ z, U (P z) + V (A z) = z

namespace Implicit
variable {T : Type} [Fintype T] (S : Implicit K I X J T)

def second (x y : X → K) (j : J) :=
  quadratic (S.coeff j) (fun z => S.L z j) (fun z => S.B z j) x y

theorem second_flip (u v : X → K) : S.second u v = S.second v u := by
  funext i; unfold second quadratic; ring

def slice2 (x : X → K) : MapV K X J where
  toFun := S.second x
  map_add' f g := by ext; simp [second,quadratic]; ring
  map_smul' a x := by ext; simp [second,quadratic]; ring

def secondLift (a b : I → K) := S.second (S.U a) (S.U b)

def slope (v : I → K) (i : J) := S.unary i * S.L (S.U v) i

/-- Product and chain rules at a moving evaluation. All quantities
remain in the field, so no smoothness of an inverse at the limit is needed. -/
structure Along (δ : Motion K) (v : I → K) (res : T → K) : Prop where
  inputs : ∀ z, δ.vec (S.P z) = S.P (δ.vec z)
  tests : ∀ z, δ.vec (S.R z) = S.R (δ.vec z)
  errors : δ.vec res = S.R (S.U v)
  jac : ∀ z, δ.vec (S.A z) = S.A (δ.vec z) + S.second (S.U v) z
  curve : ∀ x y i, δ (S.second x y i) =
    S.second (δ.vec x) y i + S.second x (δ.vec y) i + S.slope v i * S.second x y i

variable {S} {res : T → K} {v : I → K} {δ : Motion K}

theorem Along.tangent (h : S.Along δ v res) (a : I → K) :
    δ.vec (S.U a) = S.U (δ.vec a) - S.V (S.secondLift v a) := by
  have h1 := h.inputs (S.U a)
  rw [S.pu] at h1
  have h2 := h.jac (S.U a)
  rw [S.au,Motion.vec_zero] at h2
  have he : S.A (δ.vec (S.U a)) = - S.secondLift v a := eq_neg_of_add_eq_zero_left h2.symm
  exact (S.decompose _).symm.trans (by rw [← h1,he,map_neg,sub_eq_add_neg])

variable (S)
def testGradient : MapV K I T := S.R.comp S.U

theorem Along.testGradient {S : Implicit K I X J T} (h : S.Along δ v res) (a : I → K) :
    δ.vec (S.testGradient a) = S.testGradient (δ.vec a) - S.R (S.V (S.secondLift v a)) := by
  simp only [Implicit.testGradient,LinearMap.comp_apply,h.tests,h.tangent,map_sub]

omit [Fintype B] in
theorem second_rank (out : B → J → K) :
    Terms (fun (a b : I → K) (z : B) => dp (S.secondLift a b) (out z)) (2*size J) := by
  rw [mul_comm]
  unfold dp
  apply Terms.total (r:=2) (T:=fun i (a b : I → K) (z : B) => S.secondLift a b i * out z i)
  intro i
  let f := fun a => S.L (S.U a) i
  let g := fun a => S.B (S.U a) i
  let w := fun z => out z i
  convert ((Terms.one f g w).add (Terms.one g f w)).scale (S.coeff i) using 1
  funext a b z; unfold f g w secondLift second quadratic; ring

end Implicit

end MatrixComplexity.LimitedRandomness
