import MatrixComplexityLean.SeedChain
import MatrixComplexityLean.SeedIsolate

/-! # The linked-disk stationary equations for a finite family of paths -/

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


theorem ready.germ (h : ready S μ u R)
    (hy : ∀ᶠ r in puncture, down b.L r y ∈ disk (DiskVars A p d q) R) (i : A) :
    (S i).valid b.L.lift b.ext.ops (input b.L.lift (up b.L u) μ y i) := by
  apply b.ext.valid
  filter_upwards [hy,read_input b.ext u μ y i] with r hr he
  rw [he]
  exact h _ hr i

theorem fixed_path {δ : Motion K} (hC : S.vars ⊆ C)
    (hd : ∀ a ∈ C, δ (b.L.lift a) = 0) (i : A) :
    (S i).Fixed b.L.lift δ := fun a ha =>
  hd a (hC (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩))

theorem Isolated.transfer (h : Isolated S μ u R) (hC : S.vars ⊆ C) (hm : μ ∈ C) :
    Transfer b h.valley (total S b.L.lift b.ext.ops (up b.L u) μ)
      (field S b.L.lift b.ext.ops (up b.L u) μ) where
  cost := read_total S b.ext u μ
  force := read_field S b.ext u μ
  time y hy := differentiate S (funext fun _ => b.fixed _) (b.fixed μ)
    (fun _ _ _ => b.fixed _) b.compatible.1 (h.ok.germ b hy)
  base y hy j := differentiate S (b.wu j) ((b.constants _ hm).2 j)
    (fixed_path b hC (fun a e => (b.constants a e).2 j)) (b.compatible.2.2 j) (h.ok.germ b hy)

theorem Isolated.solution (h : Isolated S μ u R) (hC : S.vars ⊆ C) (hm : μ ∈ C)
    (top : NoRetraction) (hR : 0 < R) (hr : R ∈ C) :
    ∃ y, (∀ i, (S i).valid b.L.lift b.ext.ops (input b.L.lift (up b.L u) μ y i)) ∧
      Tiny b.L y ∧ field S b.L.lift b.ext.ops (up b.L u) μ y =
        b.t • push (up b.L w) y := by
  obtain ⟨z,hz,hv,hg⟩ := stationary b top hR hr (h.transfer b hC hm)
  exact ⟨z,h.ok.germ b hz,hv,hg⟩

end Family

end MatrixComplexity.LimitedRandomness
