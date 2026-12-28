import MatrixComplexityLean.SeedDirectional
import MatrixComplexityLean.SeedActive

/-! # Rank-one identities for left and right block probes -/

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

variable {U : Set (XY p d q → ℝ)}
variable {W H : SpaceV (Zed p q)} {S T : Finset (Fin d)} {k : Fin d}
  {u v : XY p d q → ℝ} {L : MapV ℝ (XYZ p d q) I}
variable {V : Set (XY p d q → ℝ)}
variable {M : Zed p q → ℝ} {i : Fin p} {j : Fin q}
    {a : Fin p → ℝ} {b : Fin q → ℝ}


theorem rankOne.left (h : rankOne M) (a : Fin p → ℝ) (x : XY p d q → ℝ) (i : Fin p) (j : Fin q) :
    M (i,j) • atL a (changeAt x M) = dp a (col j M) • atR (row i M) x := by
  funext k
  simp only [Pi.smul_apply,smul_eq_mul,atL_eval,change_left,atR_eval,dp,col,row,dropTo,
    LinearMap.coe_mk,AddHom.coe_mk,LinearMap.id_apply,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  exact Finset.sum_congr rfl fun s _ => by linear_combination (a r * x (.inr (k,s))) * h i r j s

theorem rankOne.right (h : rankOne M) (b : Fin q → ℝ) (x : XY p d q → ℝ) (i : Fin p) (j : Fin q) :
    M (i,j) • atR b (changeAt x M) = dp b (row i M) • atL (col j M) x := by
  funext k
  simp only [Pi.smul_apply,smul_eq_mul,atR_eval,change_right,atL_eval,dp,col,row,dropTo,
    LinearMap.coe_mk,AddHom.coe_mk,LinearMap.id_apply,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  exact Finset.sum_congr rfl fun r _ => by linear_combination (b s * x (.inl (r,k))) * h i r j s

def oneOn (L : MapV ℝ (XYZ p d q) I) (U : Set (XY p d q → ℝ)) :=
  ∀ u ∈ U, ∀ M ∈ normals L u, rankOne M

def killsL (a : Fin p → ℝ) (j : Fin q) := LinearMap.ker ((dotDual a).comp (col j))
def killsR (b : Fin q → ℝ) (i : Fin p) := LinearMap.ker ((dotDual b).comp (row i))

theorem anyPair (hm : M (i,j) ≠ 0) (y z : Fin d → ℝ) :
    ∃ x : XY p d q → ℝ, atR (row i M) x = y ∧ atL (col j M) x = z := by
  refine ⟨Sum.elim (fun t => if i=t.1 then z t.2 / M (i,j) else 0)
    (fun t => if j=t.2 then y t.1 / M (i,j) else 0),?_,?_⟩
  · funext k
    simp [atR_eval,row,dropTo,mul_ite,mul_div_cancel₀ _ hm]
  · funext k
    simp [atL_eval,col,dropTo,mul_ite,mul_div_cancel₀ _ hm]

end Geometry

end MatrixComplexity.LimitedRandomness
