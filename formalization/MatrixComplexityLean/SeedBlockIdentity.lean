import MatrixComplexityLean.SeedSplit

/-! # The accepted compressed product is a weighted error identity -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Construction
variable [RCLike F] {R : Rules F} {P Q B C : Bank F I} {f g : Signal F I}
  {out : (I → F) → Bill} {u₁ u₂ v₁ v₂ : ℕ}


variable (L : Split p a r) (M : Split q b s)
variable (x : XYZ p d q → F) (h : Fin a → ℕ) (g : Fin b → ℕ)

theorem error_formula (i : Fin r) (j : Fin s) :
    errorOf (encode L M x h g) (i,j) =
      ∑ z : Fin a × Fin b, ((h z.1:F)*(g z.2:F))*blockErr L M x i j z := by
  change encC L M x h g i j - ∑ k, encL L x h i k * encR M x g k j = _
  simp only [blockErr,mul_sub,Finset.sum_sub_distrib,encC,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin a × Fin b))]
  apply Finset.sum_congr rfl
  intro k _
  rw [encL,encR,Finset.sum_mul,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem error_read (i : Fin r) (j : Fin s) (z : Fin a × Fin b) :
    blockErr L M x i j z =
      readTwo (errorOf x) Prod.mk (L.pick z.1 i) (M.pick z.2 j) := by
  unfold blockErr blockC blockL blockR
  cases L.pick z.1 i <;> cases M.pick z.2 j <;> simp [readAt,readTwo]
  rfl


theorem error_zero : Correct x ↔ errorOf x=0 := sub_eq_zero.symm

theorem correct_encoded (hc : Correct x) : Correct (encode L M x h g) := by
  rw [error_zero]
  ext ⟨i,j⟩
  rw [error_formula]
  apply Finset.sum_eq_zero
  intro z _
  rw [error_read,(error_zero x).mp hc]
  cases L.pick z.1 i <;> cases M.pick z.2 j <;> simp [readTwo]

variable [Fintype A] (N : Nodes A)

def shrink (t : A) := encode L M x (N.left t) (N.right a t)

theorem correct_recovered {T : Finset A} (ht : a*b ≤ T.card)
    (hh : ∀ t ∈ T, Correct (shrink L M x N t)) : Correct x := by
  rw [error_zero]
  ext ⟨i,j⟩
  obtain ⟨u,i',hi⟩ := L.cover i
  obtain ⟨v,j',hj⟩ := M.cover j
  have hz := N.blocks (blockErr L M x i' j') ht (fun t ht =>
    (error_formula L M x (N.left t) (N.right a t) i' j').symm.trans
      (congrFun ((error_zero _).mp (hh t ht)) _))
  have he := congrFun hz (u,v)
  rw [error_read] at he
  simpa only [hi,hj,readTwo,Pi.zero_apply] using he

end Construction

end Machines

end MatrixComplexity.LimitedRandomness
