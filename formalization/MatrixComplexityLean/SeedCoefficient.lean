import MatrixComplexityLean.SeedSliceBorder

/-! # Extending a fixed linear transformation to definable germs -/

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

variable [RCLike F] {L : Lens F K} (M : MapV F I J)

def entries := Finset.univ.biUnion fun j => Finset.univ.image fun i => M (basisV F i) j

def extendMap (L : Lens F K) (M : MapV F I J) : MapV K I J :=
  LinearMap.pi fun j => dotDual (fun i => L.lift (M (basisV F i) j))

theorem basis_expand (x : I → F) (j : J) :
    ∑ i, M (basisV F i) j * x i = M x j := by
  conv_rhs => rw [← ext_sum x,map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

theorem extend_read (L : Lens F K) (x : I → K) : ∀ᶠ t in puncture,
    down L t (extendMap L M x) = M (down L t x) := by
  have he (j : J) := down_dp L (fun i => L.lift (M (basisV F i) j)) x
  filter_upwards [eventually_all.mpr he, eventually_all.mpr fun j =>
    down_up L (fun i => M (basisV F i) j)] with t h ha
  funext j
  have ht := h j
  rw [show down L t (fun i => L.lift (M (basisV F i) j)) =
    (fun i => M (basisV F i) j) from ha j] at ht
  exact ht.trans (basis_expand _ _ _)

theorem extend_fixed {δ : Motion K} (h : ∀ a ∈ entries M, δ (L.lift a) = 0) (x : I → K) :
    δ.vec (extendMap L M x) = extendMap L M (δ.vec x) := by
  funext j
  let a := fun i => L.lift (M (basisV F i) j)
  have he : δ.vec a = 0 := funext fun i =>
    h _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨i,Finset.mem_univ _,rfl⟩⟩)
  change δ (dp a x) = dp a (δ.vec x)
  rw [δ.dot,he,nil_dp,zero_add]

theorem ExprVec.applyMap {o : Alphabet F} {f : Sample F X → I → F} (h : ExprVec o f) :
    ExprVec o (fun y => M (f y)) := by
  intro j
  have e : (fun y => M (f y) j) = (fun y => ∑ i, M (basisV F i) j * f y i) :=
    funext fun y => (basis_expand M _ j).symm
  rw [e]
  exact Expr.sum _ fun i => (Expr.const _).mul (h i)

theorem extend_tiny {x : I → K} (h : Tiny L x) : Tiny L (extendMap L M x) := fun _ =>
  h.dot' (fun i => (L.near_lift _).limited)

end MatrixComplexity.LimitedRandomness
