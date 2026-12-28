import MatrixComplexityLean.TopXor
import MatrixComplexityLean.TopSupport
import MatrixComplexityLean.TopPerturb

/-! # A branchwise division-free signed encoding of ternary tests -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open ArithmeticFormula

def codeBit (a : Ordering) (b : Bool) : Bit :=
  match a with
  | .lt => 1
  | .eq => if b then 0 else 1
  | .gt => 0

theorem codeBit_inj (a d : Ordering) (h : ∀ b, codeBit a b = codeBit d b) : a = d := by
  have h1 := h true
  have h2 := h false
  cases a <;> cases d <;> simp [codeBit] at *

abbrev signsSize (I : Type) [Fintype I] := Fintype.card (Bool × I)

def pack (v : I → Ordering) : Bits (signsSize I) :=
  let e := (Fintype.equivFin (Bool × I)).symm
  fun j => codeBit (v (e j).2) (e j).1

theorem pack_injective : Function.Injective (pack (I := I)) := by
  intro v w he
  funext i
  apply codeBit_inj
  intro b
  simpa [pack] using congrFun he (Fintype.equivFin (Bool × I) (b,i))

def signedShift (z : Data I) (k : ℕ) (i : I) (b : Bool) :=
  let a := coeff z k
  let y := z i * (2*(a+coeff z (k-1)))
  if b then y+a else y-a

theorem shifted_correct (z : Data I) {k : ℕ} (hk : (support z).card = k) (i : I) (b : Bool) :
    HoldsBit (signedShift z k i b) (codeBit (sign (z i)) b) := by
  obtain ⟨ha,hu⟩ := gap_zero z hk
  rcases lt_trichotomy (z i) 0 with h|h|h
  · specialize hu i h.ne
    rw [abs_of_neg h,neg_mul] at hu
    simp only [sign,h,↓reduceIte,codeBit]
    exact Or.inr ⟨by unfold signedShift; dsimp; split <;> linarith,rfl⟩
  · cases b
    · exact Or.inr ⟨by simp [signedShift,h,ha],by simp [codeBit,sign,h]⟩
    · exact Or.inl ⟨by simp [signedShift,h,ha],by simp [codeBit,sign,h]⟩
  · specialize hu i h.ne'
    rw [abs_of_pos h] at hu
    simp only [sign,h.not_gt,h.ne',↓reduceIte,codeBit]
    exact Or.inl ⟨by unfold signedShift; dsimp; split <;> linarith,rfl⟩

variable {C k : ℕ}

theorem encode (h : FastProductTree C) (hk : k ≤ Fintype.card I) :
    ∃ g : Data I → Data (Fin (signsSize I)), DF g (scaleCost C (Fintype.card I)) ∧
    ∀ z, (support z).card = k → ∀ j, HoldsBit (g z j) (pack (sign ∘ z) j) := by
  let p (j : Bool × I) : Formula (I ⊕ (Unit ⊕ Unit)) :=
    let a := Formula.read (.inr (.inl ()))
    let b := Formula.read (.inr (.inr ()))
    let y := Formula.binary .mul (.read (.inl j.2)) (.binary .mul (.scalar 2) (.binary .add a b))
    if j.1 then .binary .add y a else .binary .sub y a
  have hs : DF (fun z (j : Bool × I) => signedShift z k j.2 j.1) (scaleCost C (Fintype.card I)) := by
    have ha := coeff_cost h hk
    have hb := coeff_cost (I := I) h (show k-1 ≤ Fintype.card I by omega)
    apply ((ha.pair hb).keepInputs.thenDo (df_formula p)).mono _ |>.congr
    · rintro z ⟨b,i⟩; cases b <;> rfl
    · have he : ∀ j, (p j).operations = 4 := by rintro ⟨b,i⟩; cases b <;> rfl
      simp [he,scaleCost]; omega
  exact ⟨_,hs.view (Fintype.equivFin (Bool × I)).symm,fun z hz j => shifted_correct z hz _ _⟩

end MatrixComplexity.BatchedTop1
