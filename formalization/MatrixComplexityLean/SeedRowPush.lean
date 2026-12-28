import MatrixComplexityLean.SeedMachines

/-! # Affine registers and one fresh nonlinear variable -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

variable [RCLike F] {R : Rules F} {U V : Set (I → F)} {P Q : Bank F I}
  {f g : Signal F I} {out : (I → F) → Bill}
variable [Fintype I]
open Straight
local notation "ι" => RingHom.id F
variable {T : Type} [Fintype T] (S : Straight F I T m)

def signalRow (i : J) : Row F J := ⟨0,basisV F i⟩
def constRow (c : F) : Row F J := ⟨c,0⟩
def plus (r s : Row F J) : Row F J := ⟨r.bias+s.bias,r.wt+s.wt⟩
def times (c : F) (r : Row F J) : Row F J := ⟨c*r.bias,c • r.wt⟩
def minus (r s : Row F J) : Row F J := ⟨r.bias-s.bias,r.wt-s.wt⟩

theorem app_id [Fintype J] (r : Row F J) (z : J → F) :
    r.app ι z = r.bias + dp r.wt z := rfl

section
variable [Fintype J]

@[simp] theorem signalRow_app (i : J) (z : J → F) : (signalRow i).app ι z = z i := by
  rw [app_id,signalRow,basis_dp,zero_add]

@[simp] theorem constRow_app (c : F) (z : J → F) : (constRow c).app ι z = c := by
  rw [app_id,constRow,nil_dp,add_zero]

@[simp] theorem plus_app (r s : Row F J) (z : J → F) :
    (plus r s).app ι z = r.app ι z + s.app ι z := by
  simp only [app_id,plus,dp_add]; ring

@[simp] theorem times_app (c : F) (r : Row F J) (z : J → F) :
    (times c r).app ι z = c * r.app ι z := by
  simp only [app_id,times,dp_scale,mul_add]

@[simp] theorem minus_app (r s : Row F J) (z : J → F) :
    (minus r s).app ι z = r.app ι z - s.app ι z := by
  simp only [app_id,minus,dp_sub]; ring
end

def snoc (x : Reg I m → F) (c : F) : Reg I (m+1) → F :=
  Sum.elim (fun i => x (.inl i)) (Fin.snoc (fun i => x (.inr i)) c)

@[simp] theorem snoc_old (x : Reg I m → F) (c : F) (i : Fin m) :
    snoc x c (.inr i.castSucc) = x (.inr i) := by simp [snoc]

@[simp] theorem snoc_new (x : Reg I m → F) (c : F) :
    snoc x c (.inr (Fin.last m)) = c := by simp [snoc]

def nextRow (r : Row F (Reg I m)) : Row F (Reg I (m+1)) := ⟨r.bias,snoc r.wt 0⟩

@[simp] theorem next_app (r : Row F (Reg I m)) (x : Reg I m → F) (c : F) :
    (nextRow r).app ι (snoc x c) = r.app ι x := by
  simp only [app_id,nextRow,dp,Fintype.sum_sum_type,Fin.sum_univ_castSucc,snoc_old,snoc_new,
    zero_mul,add_zero]
  rfl

end Machines

end MatrixComplexity.LimitedRandomness
