import MatrixComplexityLean.SeedTrace
import MatrixComplexityLean.SeedGateLaw

/-! # The regular triangular Jacobian and the two gate factors -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Straight

variable [Field F] {T : Type} [Fintype T]
variable (S : Straight F I T m) (σ : F →+* K) (o : Alphabet K)

variable (y : Reg I m → K)

def tangentRows : MapV K (Reg I m) (Fin m) where
  toFun x i := (S.gate i).op.linear ((S.gate i).left.app σ y) ((S.gate i).right.app σ y)
    (y (.inr i)) ((S.gate i).left.lin σ x) ((S.gate i).right.lin σ x) (x (.inr i))
  map_add' x z := by
    funext i
    cases ho : (S.gate i).op <;> simp [ho,Op.linear,mul_add,add_mul] <;> ring
  map_smul' c x := by
    funext i
    cases ho : (S.gate i).op <;> simp [ho,Op.linear] <;> ring

def firstRows : MapV K (Reg I m) (Fin m) where
  toFun x i := (S.gate i).op.fst ((S.gate i).left.lin σ x) (x (.inr i))
  map_add' x z := by funext i; cases ho : (S.gate i).op <;> simp [ho,Op.fst]
  map_smul' c x := by funext i; cases ho : (S.gate i).op <;> simp [ho,Op.fst]

def secondRows : MapV K (Reg I m) (Fin m) where
  toFun x i := (S.gate i).op.snd ((S.gate i).left.lin σ x)
    ((S.gate i).right.lin σ x) (x (.inr i))
  map_add' x z := by funext i; cases ho : (S.gate i).op <;> simp [ho,Op.snd]
  map_smul' c x := by funext i; cases ho : (S.gate i).op <;> simp [ho,Op.snd]

def coeff (i : Fin m) := (S.gate i).op.factor ((S.gate i).left.app σ y) (y (.inr i))
def unary (K : Type) [Field K] (i : Fin m) : K := (S.gate i).op.unary

def jac := merge (Inputs I m K) (S.tangentRows σ y)

theorem injective (h : ∀ i, S.good σ o i y) :
    Function.Injective (S.jac σ y) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have e : ∀ a, z (.inl a) = (0:Reg I m → K) (.inl a) := fun a => congrFun hz (.inl a)
  funext i
  cases i with
  | inl a => exact e a
  | inr i =>
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have he := S.gate_before σ (i:=i) ⟨e,ih⟩
      simp only [map_zero] at he
      refine Op.clear_output (c:=y (.inr i)) (h i) _ ?_
      have hx : S.tangentRows σ y z i = 0 := congrFun hz (.inr i)
      simpa only [tangentRows,LinearMap.coe_mk,AddHom.coe_mk,he.1,he.2] using hx

def invert (h : ∀ i, S.good σ o i y) :=
  (LinearEquiv.ofBijective (S.jac σ y)
    (LinearMap.injective_iff_surjective.mp (S.injective σ o y h) |>
      fun e => ⟨S.injective σ o y h,e⟩)).symm

def lift (h : ∀ i, S.good σ o i y) (z : Reg I m → K) := S.invert σ o y h z

theorem lift_eq (h : ∀ i, S.good σ o i y) (z : Reg I m → K) :
    S.jac σ y (S.lift σ o y h z) = z :=
  (S.invert σ o y h).symm_apply_apply z

def system (x : I → K) (h : S.valid σ o x) :
    Implicit K I (Reg I m) (Fin m) T :=
  let r := S.run σ o x
  let e := S.invert σ o r h
  { P := Inputs I m K
    A := S.tangentRows σ r
    U := e.toLinearMap.comp (merge LinearMap.id 0)
    V := e.toLinearMap.comp (merge 0 LinearMap.id)
    R := S.R σ
    L := S.firstRows σ
    B := S.secondRows σ
    coeff := S.coeff σ r
    unary := S.unary K
    same i := by
      unfold unary
      cases ho : (S.gate i).op <;> simp [Op.unary,firstRows,secondRows,ho,Op.fst,Op.snd]
    pu a := funext fun i => congrFun (S.lift_eq σ o r h (Sum.elim a 0)) (.inl i)
    au a := funext fun i => congrFun (S.lift_eq σ o r h (Sum.elim a 0)) (.inr i)
    pv a := funext fun i => congrFun (S.lift_eq σ o r h (Sum.elim 0 a)) (.inl i)
    av a := funext fun i => congrFun (S.lift_eq σ o r h (Sum.elim 0 a)) (.inr i)
    decompose z := by
      apply S.injective σ o r h
      rw [map_add]
      change S.jac σ r (S.lift σ o r h _) + S.jac σ r (S.lift σ o r h _) = _
      rw [S.lift_eq σ o r h,S.lift_eq σ o r h]
      funext i
      cases i <;> simp [merge,jac] }

end Straight

end MatrixComplexity.LimitedRandomness
