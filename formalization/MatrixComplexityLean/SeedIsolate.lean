import MatrixComplexityLean.SeedPerturb
import MatrixComplexityLean.SeedLift

/-! # Jointly isolating paths give a linked pair of disks -/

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

variable (u : XY p d q → ℝ) (y : DiskVars A p d q → ℝ)
local notation "ι" => RingHom.id ℝ

structure Isolated (R : ℝ) : Prop where
  ok : ready S μ u R
  flat : ∀ v ∈ disk (A × XY p d q) R,
    ∀ i, (S i).res ι realOps (input ι u μ (vert (Zed p q) v) i) = 0
  only : ∀ e ∈ disk (Zed p q) R,
    (∀ i, (S i).res ι realOps (input ι u μ (hori (A × XY p d q) e) i) = 0) → e = 0

theorem cost_zero :
    total S ι realOps u μ y = 0 ↔
      ∀ i, (S i).res ι realOps (input ι u μ y i) = 0 := by
  let r (i : A) := (S i).res ι realOps (input ι u μ y i)
  have h (i) : 0 ≤ halfSquare (r i) := div_nonneg (Link.pos _) (by norm_num)
  constructor
  · intro he i
    have hu : halfSquare (r i) ≤ total S ι realOps u μ y :=
      Finset.single_le_sum (f:=fun j => halfSquare (r j)) (fun j _ => h j) (Finset.mem_univ i)
    rw [he] at hu
    apply Link.definite
    simpa using (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp hu
  · intro he; simp [total,he,halfSquare]

variable {S u μ} {R : ℝ}

def Isolated.valley (h : Isolated S μ u R) : Valley (Zed p q) (A × XY p d q) R where
  cost := total S ι realOps u μ
  force := field S ι realOps u μ
  analytic := fun _ => h.ok.analytic
  derivative := fun _ => h.ok.line
  flat x hx := (cost_zero _ _ _ _).mpr (h.flat _ hx)
  minimum x _ := Finset.sum_nonneg fun _ _ => div_nonneg (Link.pos _) (by norm_num)
  unique x hx he := h.only x hx ((cost_zero _ _ _ _).mp he)
  expr := (Expr.sim realOps).total S u μ (y:=fun v : Sample ℝ (DiskVars A p d q) => v.2)
    (z:=0) fun j => Expr.var j
  expr_grad := fun i => (Expr.sim realOps).field S u μ
    (y:=fun v : Sample ℝ (DiskVars A p d q) => v.2) (z:=0) (fun j => Expr.var j) i

end Family

end MatrixComplexity.LimitedRandomness
