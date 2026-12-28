import MatrixComplexityLean.SeedJets

/-! # Instantiating joint recovery from regular stationary paths -/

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

open Link
namespace Family

variable {M N : A → ℕ} (S : Family A p d q M N)
variable (σ : ℝ →+* K) (o : Alphabet K) (u : XY p d q → K) (μ : ℝ) (y : DiskVars A p d q → K)

theorem lane_pair (w : Zed p q → K) (i : A) (v : XY p d q → K) :
    dp (push w y) (lane p d q i v) = dp (shift σ 1 i y) v := by
  rw [push_pair]
  simp only [dp,Fintype.sum_prod_type]
  simp [lane,Link.left,Link.right,mul_ite,shift]

variable [CharZero K] {C : Finset ℝ} {u : XY p d q → ℝ} {w : Zed p q → ℝ}
    (b : Coordinates realOps K (XY p d q) (Zed p q) C u w)
variable {S μ} {R : ℝ} {y : DiskVars A p d q → K}


variable {b}
theorem Solution.path (h : Solution b S 1 y) (i : A) (a : XY p d q → K) :
    dp (jets b h i).g (base (jacobian (point b.L.lift (up b.L u) 1 y i)) a) =
      dp (shift b.L.lift 1 i y) a := by
  rw [h.grad,dp_scale,← onto,h.gradient,dp_scale,lane_pair b.L.lift,inv_mul_cancel_left₀ b.nonzero]

def Solution.joint (h : Solution b S 1 y) (hd : 0 < d)
    (hh : ∀ᶠ z in 𝓝 u, ∀ i, (S i).res (RingHom.id ℝ) realOps (graphPoint z) = 0) :
    Joint b.L p d q M where
  u := up b.L u
  w := up b.L w
  v i := shift b.L.lift 1 i y
  e := Link.left y
  E := jets b h
  U := b.U
  W := b.W
  du := b.du
  dw := b.dw
  wu := b.wu
  ru := fun i => (b.upMotion i).regular
  rw' := fun i => (b.wtMotion i).regular
  tv i j := by
    change b.L.Small (b.L.lift 1 * y (.inr (i,j)))
    rw [map_one,one_mul]
    exact h.tiny _
  te := fun j => h.tiny (.inl j)
  path := h.path
  common := h.common
  left := h.along_u
  right := h.along_w
  hess := h.bound hd hh
  third := h.third

theorem Isolated.pick (b : Coordinates realOps K (XY p d q) (Zed p q) C u w)
    (h : Isolated S μ u R) (hC : S.vars ⊆ C) (hm : μ ∈ C)
    (top : NoRetraction) (hR : 0 < R) (hr : R ∈ C) :
    ∃ y, Solution b S μ y := by
  obtain ⟨z,hz,hv,hg⟩ := h.solution b hC hm top hR hr
  exact ⟨z,hz,hv,hg,hC⟩

end Family

end MatrixComplexity.LimitedRandomness
