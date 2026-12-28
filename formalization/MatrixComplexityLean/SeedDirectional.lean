import MatrixComplexityLean.SeedFoot

/-! # Block coordinates of a displaced conormal -/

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


def rankOne (M : Zed p q → ℝ) :=
  ∀ i a : Fin p, ∀ j b : Fin q, M (i,j)*M (a,b) = M (i,b)*M (a,j)

def pieceL (k : Fin d) : MapV ℝ (XY p d q) (Fin p) :=
  dropTo LinearMap.id fun i => .inl (i,k)
def pieceR (k : Fin d) : MapV ℝ (XY p d q) (Fin q) :=
  dropTo LinearMap.id fun i => .inr (k,i)

def atL (a : Fin p → ℝ) : MapV ℝ (XY p d q) (Fin d) :=
  LinearMap.pi fun k => (dotDual a).comp (pieceL k)
def atR (b : Fin q → ℝ) : MapV ℝ (XY p d q) (Fin d) :=
  LinearMap.pi fun k => (dotDual b).comp (pieceR k)

theorem atL_eval (a : Fin p → ℝ) (x : XY p d q → ℝ) (k : Fin d) :
    atL a x k = ∑ i, a i*x (.inl (i,k)) := rfl
theorem atR_eval (b : Fin q → ℝ) (x : XY p d q → ℝ) (k : Fin d) :
    atR b x k = ∑ j, b j*x (.inr (k,j)) := rfl

def changeAt (x : XY p d q → ℝ) (M : Zed p q → ℝ) := adj (jacobian x) M

theorem change_left (x : XY p d q → ℝ) (M : Zed p q → ℝ) (i : Fin p) (k : Fin d) :
    changeAt x M (.inl (i,k)) = atR (row i M) x k := by
  change dp (prod2 x (basisV ℝ (.inl (i,k)))) M = ∑ j, M (i,j)*x (.inr (k,j))
  simp [dp,prod2,basisV,Fintype.sum_prod_type,Prod.ext_iff,ite_and,ite_mul,mul_comm]

theorem change_right (x : XY p d q → ℝ) (M : Zed p q → ℝ) (j : Fin q) (k : Fin d) :
    changeAt x M (.inr (k,j)) = atL (col j M) x k := by
  change dp (prod2 x (basisV ℝ (.inr (k,j)))) M = ∑ i, M (i,j)*x (.inl (i,k))
  simp [dp,prod2,basisV,Fintype.sum_prod_type,Prod.ext_iff,ite_and,ite_mul,mul_comm]

theorem displaced {x : XY p d q → ℝ} {t : ℝ} (ht : t ≠ 0)
    {M : Zed p q → ℝ} (hm : M ∈ normals L (u+t • x)) :
    changeAt x M ∈ LinearMap.range (pull L u) := by
  obtain ⟨a,ha,rfl⟩ := hm
  have hh : pull L u a + t • changeAt x (adj (window L) a) = 0 := by
    apply ext_dp
    intro v
    have hz := adj_spec (slope L (u+t • x)) v a
    rw [show adj (slope L (u+t • x)) a = 0 from ha,variation,dp_nil,dp_add,dp_scale,
      adj_spec,adj_spec] at hz
    rw [dp_add,dp_scale,dp_comm _ v,dp_comm (changeAt _ _),changeAt,← adj_spec,nil_dp]
    exact hz
  refine ⟨(-t⁻¹) • a,?_⟩
  rw [map_smul,eq_neg_of_add_eq_zero_left hh,neg_smul,smul_neg,neg_neg,inv_smul_smul₀ ht]

end Geometry

end MatrixComplexity.LimitedRandomness
