import MatrixComplexityLean.SeedOperands

/-! # Unused second slots at unary gates can be set to zero -/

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


open Straight
variable {T : Type} [Fintype T] (S : Straight ℝ I T m)
local notation "ι" => RingHom.id ℝ

def binary : Op → Bool
  | .mul | .div => true
  | _ => false

def normalized :=
  ∀ i, binary (S.gate i).op=false → ∀ z, (S.gate i).right.lin ι z=0

def blank (J : Type) : Row ℝ J := ⟨0,0⟩

def clean : Straight ℝ I T m where
  gate i := { S.gate i with
    right := if binary (S.gate i).op then (S.gate i).right else blank _ }
  prior i j h := by
    obtain ⟨h₁,h₂⟩ := S.prior i j h
    exact ⟨h₁,by split <;> first | exact h₂ | rfl⟩
  test := S.test

theorem normalized_clean : normalized (clean S) := by
  intro i hi z
  change binary (S.gate i).op=false at hi
  simp [clean,hi,blank,Row.lin,dotDual,dp]

theorem clean_run (x) : (clean S).run ι realOps x = S.run ι realOps x := by
  symm
  apply (clean S).run_unique
  · rfl
  intro i
  rw [S.out]
  cases h : (S.gate i).op <;> simp [step,Op.act,clean,h,binary]

theorem clean_valid (x) : (clean S).valid ι realOps x ↔ S.valid ι realOps x := by
  simp only [valid,clean_run]
  apply forall_congr'
  intro i
  cases h : (S.gate i).op <;> simp [good,Op.valid,clean,h,binary]

theorem clean_res (x) : (clean S).res ι realOps x = S.res ι realOps x := by
  rw [res,res,clean_run]
  rfl

end Singular

end MatrixComplexity.LimitedRandomness
