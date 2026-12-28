import MatrixComplexityLean.SeedTwo
import MatrixComplexityLean.SeedOneSided

/-! # Coordinates of the bilinear Hessian -/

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

namespace Double

variable {M N : Zed p q → ℝ} {E : MapV ℝ (Fin 2) (Fin p)} {F : MapV ℝ (Fin 2) (Fin q)}

def mv (M : Zed p q → ℝ) : MapV ℝ (Fin q) (Fin p) :=
  LinearMap.pi fun i => dotDual (row i M)

theorem mval (M : Zed p q → ℝ) (y : Fin q → ℝ) (i : Fin p) :
    mv M y i = dp (row i M) y := rfl

theorem mv_basis (M : Zed p q → ℝ) (j : Fin q) : mv M (basisV ℝ j) = col j M := by
  funext i
  rw [mval,dp_basis]; rfl

theorem tv_basis (M : Zed p q → ℝ) (i : Fin p) : adj (mv M) (basisV ℝ i) = row i M := by
  funext j
  change dp (mv M (basisV ℝ j)) (basisV ℝ i) = _
  rw [mv_basis,dp_basis]; rfl

theorem tvval (M : Zed p q → ℝ) (x : Fin p → ℝ) (j : Fin q) :
    adj (mv M) x j = dp (col j M) x := by
  change dp (mv M (basisV ℝ j)) _ = _
  rw [mv_basis]

theorem mv_inj : Function.Injective (mv (p:=p) (q:=q)) := by
  intro M N h
  funext ⟨i,j⟩
  have hh := LinearMap.congr_fun h (basisV ℝ j)
  rw [mv_basis,mv_basis] at hh
  exact congrFun hh i

theorem adj_comp (A : MapV ℝ I J) (B : MapV ℝ X I) :
    adj (A.comp B) = (adj B).comp (adj A) := by
  apply LinearMap.ext; intro x; apply ext_dp; intro y
  rw [dp_comm,← adj_spec,LinearMap.comp_apply,LinearMap.comp_apply,adj_spec _ (B y),
    adj_spec B,dp_comm]

theorem adj_add (A B : MapV ℝ I J) : adj (A+B) = adj A + adj B := by
  apply LinearMap.ext; intro x; funext j
  change dp ((A+B) (basisV ℝ j)) x = dp (A (basisV ℝ j)) x + dp (B (basisV ℝ j)) x
  rw [LinearMap.add_apply,dp_add]

theorem adj_smul (t : ℝ) (A : MapV ℝ I J) : adj (t • A) = t • adj A := by
  apply LinearMap.ext; intro x; funext j
  change dp ((t • A) (basisV ℝ j)) x = t * dp (A (basisV ℝ j)) x
  rw [LinearMap.smul_apply,dp_scale]

theorem mv_add (M N : Zed p q → ℝ) : mv (M+N) = mv M + mv N := by
  apply LinearMap.ext; intro x; funext i
  rw [mval,map_add,dp_add]; rfl

theorem mv_smul (M : Zed p q → ℝ) (t : ℝ) : mv (t • M) = t • mv M := by
  apply LinearMap.ext; intro x; funext i
  rw [mval,map_smul,dp_scale]; rfl

theorem hessL (x : XY p d q → ℝ) (M : Zed p q → ℝ) (k : Fin d) :
    pieceL k (changeAt x M) = mv M (pieceR k x) :=
  funext fun i => change_left x M i k
theorem hessR (x : XY p d q → ℝ) (M : Zed p q → ℝ) (k : Fin d) :
    pieceR k (changeAt x M) = adj (mv M) (pieceL k x) :=
  funext fun j => (change_right x M j k).trans (tvval _ _ _).symm

theorem pull_change (L : MapV ℝ (XYZ p d q) I) (u x : XY p d q → ℝ) (w : I → ℝ) :
    pull L (u+x) w = pull L u w + changeAt x (adj (window L) w) := by
  apply ext_dp
  intro v
  rw [dp_add,dp_comm _ v,dp_comm (pull L u w),dp_comm (changeAt _ _),
    pull,pull,changeAt,← adj_spec,← adj_spec,← adj_spec,← adj_spec]
  have h := variation L u x v 1
  rw [one_smul,one_smul] at h
  rw [h,dp_add]
  rfl

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
