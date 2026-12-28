import MatrixComplexityLean.SeedRowWidth
import MatrixComplexityLean.SeedNormalImage

/-! # The support of a conormal occurs on every inner index -/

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

namespace Geometry

def block : XY p d q → Fin d
  | .inl x => x.2
  | .inr y => y.1

def pane (k : Fin d) : ((Fin p → ℝ) × (Fin q → ℝ)) →ₗ[ℝ] (XY p d q → ℝ) where
  toFun v := Sum.elim (fun i => if k=i.2 then v.1 i.1 else 0)
    (fun j => if k=j.1 then v.2 j.2 else 0)
  map_add' v w := by
    funext i; cases i <;> simp <;> split <;> simp
  map_smul' a v := by
    funext i; cases i <;> simp <;> split <;> simp

variable {W H : SpaceV (Zed p q)} {S T : Finset (Fin d)} {k : Fin d}
  {u v : XY p d q → ℝ} {L : MapV ℝ (XYZ p d q) I}


theorem pane_injective (k : Fin d) :
    Function.Injective (pane (p:=p) (q:=q) k) := by
  intro x y h
  exact Prod.ext (funext fun i => by simpa [pane] using congrFun h (.inl (i,k)))
    (funext fun j => by simpa [pane] using congrFun h (.inr (k,j)))

theorem left_hessian (w : Zed p q → ℝ) (k : Fin d) (j : Fin q) :
    adj (jacobian (basisV ℝ (I:=XY p d q) (.inr (k,j)))) w = pane k (col j w,0) := by
  funext i
  rcases i with ⟨a,b⟩|⟨b,a⟩
  · by_cases h : k=b
    · subst b
      simp [adj,jacobian,prod2,dp,basisV,pane,col,dropTo,Fintype.sum_prod_type,ite_and,ite_mul,Prod.ext_iff]
    · simp [adj,jacobian,prod2,dp,basisV,pane,ite_and,ite_mul,Prod.ext_iff,h,Ne.symm h]
  · simp [adj,jacobian,prod2,dp,basisV,pane]

theorem right_hessian (w : Zed p q → ℝ) (k : Fin d) (i : Fin p) :
    adj (jacobian (basisV ℝ (I:=XY p d q) (.inl (i,k)))) w = pane k (0,row i w) := by
  funext t
  rcases t with ⟨a,b⟩|⟨b,a⟩
  · simp [adj,jacobian,prod2,dp,basisV,pane]
  · by_cases h : k=b
    · subst b
      simp [adj,jacobian,prod2,dp,basisV,pane,row,dropTo,Fintype.sum_prod_type,ite_and,ite_mul,Prod.ext_iff]
    · simp [adj,jacobian,prod2,dp,basisV,pane,ite_and,ite_mul,Prod.ext_iff,h,Ne.symm h]

end Geometry

end MatrixComplexity.LimitedRandomness
