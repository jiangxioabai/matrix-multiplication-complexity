import MatrixComplexityLean.SeedMinorExtension
import MatrixComplexityLean.SeedRankStable

/-! # The Hessian of a rank-one observation has rank at most twice the inner dimension -/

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

def curvature (g : Zed p q → K) : MapV K (XY p d q) (XY p d q) :=
  LinearMap.pi fun i => (dotDual g).comp (jacobian (basisV K i))

theorem curvature_at (g : Zed p q → K) (x : XY p d q → K) (i) :
    curvature g x i = dp (prod2 x (basisV K i)) g := by
  rw [prod2_swap,dp_comm]; rfl

theorem curvatureL (g : Zed p q → K) (x : XY p d q → K) (i : Fin p) (k : Fin d) :
    curvature g x (.inl (i,k)) = ∑ j, g (i,j) * x (.inr (k,j)) := by
  rw [curvature_at]
  simp [dp,prod2,basisV,Fintype.sum_prod_type,Prod.ext_iff,ite_and,ite_mul,mul_comm]

theorem curvatureR (g : Zed p q → K) (x : XY p d q → K) (j : Fin q) (k : Fin d) :
    curvature g x (.inr (k,j)) = ∑ i, g (i,j) * x (.inl (i,k)) := by
  rw [curvature_at]
  simp [dp,prod2,basisV,Fintype.sum_prod_type,Prod.ext_iff,ite_and,ite_mul,mul_comm]

theorem decompose_rank (g : Zed p q → K)
    (h : ∀ i a j b, g (i,j)*g (a,b) = g (i,b)*g (a,j)) :
    ∃ (c : Fin p → K) (r : Fin q → K), ∀ i j, g (i,j)=c i * r j := by
  by_cases hn : ∃ a b, g (a,b) ≠ 0
  · obtain ⟨a,b,he⟩ := hn
    refine ⟨fun i => g (i,b),fun j => g (a,j)/g (a,b),fun i j => ?_⟩
    rw [← mul_div_assoc,eq_div_iff he,h i a j b]
  push Not at hn
  exact ⟨0,0,fun i j => by simp [hn]⟩

theorem curvature_rank (g : Zed p q → K)
    (h : ∀ i a j b, g (i,j)*g (a,b) = g (i,b)*g (a,j)) :
    linearSize (curvature (d:=d) g) ≤ 2*d := by
  obtain ⟨c,r,hg⟩ := decompose_rank g h
  let P : MapV K (XY p d q) (Fin d⊕Fin d) := merge
    (LinearMap.pi fun k => (dotDual r).comp (dropTo LinearMap.id fun j => .inr (k,j)))
    (LinearMap.pi fun k => (dotDual c).comp (dropTo LinearMap.id fun i => .inl (i,k)))
  have hp : linearSize P ≤ 2*d := by simpa [two_mul] using (LinearMap.range P).finrank_le
  refine le_trans (size_ker (f:=P) ?_) hp
  intro x hx
  funext i
  rcases i with ⟨i,k⟩|⟨k,j⟩
  · have he : ∑ j, r j * x (.inr (k,j))=0 := congrFun hx (.inl k)
    rw [curvatureL]
    simp only [hg,mul_assoc,← Finset.mul_sum,he,mul_zero,Pi.zero_apply]
  have he : ∑ i, c i * x (.inl (i,k))=0 := congrFun hx (.inr k)
  rw [curvatureR]
  simp only [hg,mul_comm _ (r j),mul_assoc,← Finset.mul_sum,he,mul_zero,Pi.zero_apply]

end Singular

end MatrixComplexity.LimitedRandomness
