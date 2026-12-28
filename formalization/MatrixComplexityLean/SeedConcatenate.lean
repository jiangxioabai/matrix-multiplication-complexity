import MatrixComplexityLean.SeedComplete

/-! # The sharper enumeration bound for a jointly identifying family -/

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

variable [CharZero K] {C : Finset ℝ} {u : XY p d q → ℝ} {w : Zed p q → ℝ}
    (b : Coordinates realOps K (XY p d q) (Zed p q) C u w)
variable {S μ} {R : ℝ} {y : DiskVars A p d q → K}

variable {b}

theorem zero_input (i : A) (σ : ℝ →+* K) (u' : XY p d q → K) (z : DiskVars A p d q → K) :
    input σ u' 0 z i = translate u' (Link.left z) := by
  have he : shift σ 0 i z = 0 := by funext j; simp [shift]
  rw [input,point,he,add_zero]

def Solution.freeze (h : Solution b S 0 y) :
    FixedInput b.L (together (jets b h)) where
  u := up b.L u
  e := Link.left y
  w := up b.L w
  U := b.U
  W := b.W
  tiny := fun i => h.tiny (.inl i)
  regular i := (b.upMotion i).regular
  du := b.du
  wu := b.wu
  dw := b.dw
  uw := b.uw
  common j := by simp only [together,Finset.sum_apply]; exact h.common j
  input a := together.varies fun i => by rw [← zero_input i b.L.lift]; exact h.along_u i a
  output j := together.varies fun i => by rw [← zero_input i b.L.lift]; exact h.along_w i j

theorem full_recovery (hardy : HardyCoordinates realOps) (top : NoRetraction)
    (h : Identifying S) : Full ℝ (Fin p) (Fin d) (Fin q) (4 * ∑ i, M i) := by
  obtain ⟨G,instG,instC,C,x,w,b,z,_,hz⟩ := h.select hardy top 0
  apply hz.freeze.full
  rw [Finset.mul_sum]
  exact Terms.sum hz.third _

theorem enumeration (hardy : HardyCoordinates realOps) (top : NoRetraction)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) (h : Identifying S) :
    rho p d q ≤ 4 * ∑ i, (M i : ℝ) := by
  simpa using (full_recovery hardy top h).exact_lower hp hd hq

end Family

end MatrixComplexity.LimitedRandomness
