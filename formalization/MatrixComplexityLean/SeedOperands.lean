import MatrixComplexityLean.SeedCurves

/-! # The affine operand and test records of a path -/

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

namespace Straight

variable [Field F] {T : Type} [Fintype T]
variable (S : Straight F I T m) (σ : F →+* K) (o : Alphabet K)

abbrev Gates (m : ℕ) := Fin m ⊕ Fin m
abbrev Records (m : ℕ) (T : Type) := Gates m ⊕ T

def bare (I : Type) (m : ℕ) (K : Type) [Field K] : MapV K I (Reg I m) :=
  merge LinearMap.id 0

def operands : MapV K (Reg I m) (Gates m) :=
  merge (LinearMap.pi fun i => (S.gate i).left.lin σ)
    (LinearMap.pi fun i => (S.gate i).right.lin σ)

def record : MapV K I (Records m T) :=
  (merge (S.operands σ) (S.R σ)).comp (bare I m K)

theorem factors {x y : I → K} (h : S.record σ x = S.record σ y) :
    S.res σ o x = S.res σ o y := by
  let a := bare I m K (x-y)
  let v := S.run σ o y
  have he : S.record σ (x-y) = 0 := by rw [map_sub,h,sub_self]
  have hv : v+a = S.run σ o x := by
    apply S.run_unique
    · funext i
      change y i + (x i-y i) = x i
      abel
    intro i
    have h1 : (S.gate i).left.lin σ a = 0 := congrFun he (.inl (.inl i))
    have h2 : (S.gate i).right.lin σ a = 0 := congrFun he (.inl (.inr i))
    have h3 : a (.inr i) = 0 := rfl
    rw [Pi.add_apply,h3,add_zero]
    change S.run σ o y (.inr i) = _
    rw [S.out]
    simp [step,v,Row.app,map_add,h1,h2]
  rw [res,res,← hv]
  funext i
  have ht : (S.test i).lin σ a = 0 := congrFun he (.inr i)
  change (S.test i).app _ _ = (S.test i).app _ v
  rw [Row.app,map_add,ht,add_zero]
  rfl

theorem forward_bare (x z : I → K) (h : S.operands σ (bare I m K z) = 0) :
    S.forward σ o x z = bare I m K z := by
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have he : Before i (S.forward σ o x z) (bare I m K z) := ⟨fun _ => rfl,ih⟩
      have h1 : (S.gate i).left.lin σ (bare I m K z) = 0 := congrFun h (.inl i)
      have h2 : (S.gate i).right.lin σ (bare I m K z) = 0 := congrFun h (.inr i)
      rw [S.forward_out,update,(S.gate_before σ he).1,(S.gate_before σ he).2,h1,h2]
      change _ = 0
      cases (S.gate i).op <;> simp [rate]

end Straight

end MatrixComplexity.LimitedRandomness
