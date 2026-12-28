import MatrixComplexityLean.SeedCutKernel
import MatrixComplexityLean.SeedFreeInputs

/-! # Active second-derivative factors dominate the rank of the cut records -/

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

namespace Singular

open Geometry

def arguments (E : Implicit K X J (Fin m) Y) (P : MapV K I X) (A : Finset (Fin m)) :
    MapV K I (↥A ⊕ ↥A) :=
  merge (dropTo (E.L.comp (E.U.comp P)) Subtype.val)
    (dropTo (E.B.comp (E.U.comp P)) Subtype.val)

theorem active_zero {g : Op} {x y z : ℝ} (a b c : ℝ)
    (h : g.linear a b c x y z=0) (hf : g.fst x z=0) (hs : g.snd x y z=0)
    (hg : binary g=false → y=0) : z=0 ∧ x=0 ∧ y=0 := by
  cases g <;> simp_all [Op.linear,Op.fst,Op.snd,binary]

open Straight
variable {T : Type} [Fintype T] (S : Straight ℝ (XYZ p d q) T m) (u : XY p d q → ℝ)
local notation "ι" => RingHom.id ℝ

variable (A : Finset (Fin m)) (h : ∀ᶠ x in 𝓝 u, holds S x)

theorem active_rank (hn : normalized S) :
    linearSize (pull (records S A) u) ≤
      linearSize (arguments (S.system ι realOps (graphPoint u) h.self_of_nhds.1)
        (base (jacobian u)) A) := by
  let E := S.system ι realOps (graphPoint u) h.self_of_nhds.1
  let P := base (jacobian u)
  rw [pull,rank_adj]
  apply size_ker
  intro x hx
  let z := E.U (P x)
  let y := S.run ι realOps (graphPoint u)
  have hh (i : Fin m) (hi : i ∈ A) :
      z (.inr i)=0 ∧ (S.gate i).left.lin ι z=0 ∧ (S.gate i).right.lin ι z=0 := by
    apply active_zero (g:=(S.gate i).op) ((S.gate i).left.app ι y)
      ((S.gate i).right.app ι y) (y (.inr i))
    · exact congrFun (E.au (P x)) i
    · exact congrFun hx (.inl ⟨i,hi⟩)
    · exact congrFun hx (.inr ⟨i,hi⟩)
    · exact fun e => hn i e _
  refine (cut_zero S A _).mpr ⟨z,E.pu (P x),fun i hi => (hh i hi).1,?_,fun i hi => (hh i hi).2⟩
  have hd := Double.vanish_diff S u h x
  rw [diff,S.forward_eq _ _ h.self_of_nhds.1] at hd
  exact hd

end Singular

end MatrixComplexity.LimitedRandomness
