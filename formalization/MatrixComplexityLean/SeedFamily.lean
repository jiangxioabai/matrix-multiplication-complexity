import MatrixComplexityLean.SeedStationary
import MatrixComplexityLean.SeedJoint
import MatrixComplexityLean.SeedAlong

/-! # Translated traces, with either independent shifts or a fixed input -/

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

abbrev Family (A : Type) (p d q : ℕ) (M N : A → ℕ) :=
  (i : A) → Straight ℝ (XYZ p d q) (Fin (N i)) (M i)

abbrev DiskVars (A : Type) (p d q : ℕ) := Zed p q ⊕ A × XY p d q

open Link
namespace Family

variable {M N : A → ℕ} (S : Family A p d q M N)
variable (σ : ℝ →+* K) (o : Alphabet K) (u : XY p d q → K) (μ : ℝ) (y : DiskVars A p d q → K)


def vars := Finset.univ.biUnion fun i => (S i).vars

def shift (i : A) : MapV K (DiskVars A p d q) (XY p d q) where
  toFun z a := σ μ * z (.inr (i,a))
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp; ring

def err (d : ℕ) (A : Type) (K : Type) [Field K] :
    MapV K (DiskVars A p d q) (Zed p q) where
  toFun z := Link.left z
  map_add' x y := rfl
  map_smul' c x := rfl

def point (i : A) := u + shift σ μ i y

def input (i : A) := translate (point σ u μ y i) (Link.left y)

def tour (i : A) : MapV K (DiskVars A p d q) (XYZ p d q) :=
  (base (jacobian (point σ u μ y i))).comp (shift σ μ i) +
  (zz (XY p d q) K (Zed p q)).comp (err d A K)

def total :=
  ∑ i, halfSquare ((S i).res σ o (input σ u μ y i))

def slope (i : A) := (S i).force σ o (input σ u μ y i)

def field (j : DiskVars A p d q) :=
  ∑ i, dp (slope S σ o u μ y i) (tour σ u μ y i (basisV K j))

theorem pairing (v : DiskVars A p d q → K) :
    dp (field S σ o u μ y) v =
      ∑ i, dp (slope S σ o u μ y i) (tour σ u μ y i v) := by
  have he : field S σ o u μ y =
      ∑ i, adj (tour σ u μ y i) (slope S σ o u μ y i) := by
    funext j
    rw [Finset.sum_apply,field]
    exact Finset.sum_congr rfl fun i _ => by
      rw [dp_comm,adj_spec,basis_dp]
  rw [he]
  unfold dp
  simp_rw [Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  change dp (adj _ _) _ = dp _ _
  rw [dp_comm,← adj_spec,dp_comm]

theorem common (j : Zed p q) :
    field S σ o u μ y (.inl j) = ∑ i, slope S σ o u μ y i (.inr j) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : shift (d:=d) σ μ i (basisV K (.inl j)) = 0 := by
    ext; simp [shift,basisV]
  have he : tour σ u μ y i (basisV K (.inl j)) = basisV K (.inr j) := by
    rw [tour,LinearMap.add_apply,LinearMap.comp_apply,h,map_zero,zero_add]
    funext k
    cases k with
    | inl k => simp [zz,merge,basisV]
    | inr k =>
      change basisV K ((.inl j) : DiskVars A p d q) (.inl k) = _
      simp [basisV]
  rw [he,dp_basis]

def lane (p d q : ℕ) (i : A) (v : XY p d q → K) : DiskVars A p d q → K :=
  Sum.elim 0 fun j => if i=j.1 then v j.2 else 0

theorem onto (i : A) (v : XY p d q → K) :
    dp (field S σ o u 1 y) (lane p d q i v) =
      dp (slope S σ o u 1 y i) (base (jacobian (point σ u 1 y i)) v) := by
  rw [pairing,Finset.sum_eq_single i]
  · have h : shift σ 1 i (lane p d q i v) = v := by ext; simp [shift,lane]
    rw [tour,LinearMap.add_apply,LinearMap.comp_apply,h,LinearMap.comp_apply,
      show err d A K (lane p d q i v) = 0 from rfl,map_zero,add_zero]
  · intro k _ hk
    have h : shift σ 1 k (lane p d q i v) = 0 := by ext; simp [shift,lane,Ne.symm hk]
    rw [tour,LinearMap.add_apply,LinearMap.comp_apply,h,LinearMap.comp_apply,
      show err d A K (lane p d q i v) = 0 from rfl,map_zero,map_zero,add_zero,dp_nil]
  · simp

end Family

end MatrixComplexity.LimitedRandomness
