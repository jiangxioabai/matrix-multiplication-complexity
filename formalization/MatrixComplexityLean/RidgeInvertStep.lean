import MatrixComplexityLean.RidgeInvert

/-! # Assembling two recursive calls without recomputing the Schur complement -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open Matrix ArithmeticFormula

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {U : Set (Data X)} {s t m : ℕ}

set_option maxHeartbeats 1200000 in
theorem Inverts.step (hi : Fintype.card I ≤ m) (hj : Fintype.card J ≤ m)
    (ha : Inverts I s) (hs : Inverts J s) :
    Inverts (I ⊕ J) (2*s + 6 * rectWork m m m + 4*m*m) := by
  let X := (I ⊕ J) × (I ⊕ J)
  let V := pd (I ⊕ J)
  let A := fun x : Data X => (unpack x).toBlocks₁₁
  let B := fun x : Data X => (unpack x).toBlocks₁₂
  let C := fun x : Data X => (unpack x).toBlocks₂₁
  let D := fun x : Data X => (unpack x).toBlocks₂₂
  have hp (x) (hx : x ∈ V) : (fromBlocks (A x) (B x) (C x) (D x)).PosDef := by
    simpa only [A,B,C,D,fromBlocks_toBlocks] using (show (unpack x).PosDef from hx)
  let R := Stage.start V
  have hA : R.HasMat A := fun i j => ⟨(.inl i,.inl j),fun _ => rfl⟩
  obtain ⟨R₁,h₁,P⟩ := hA.invert (fun x hx => first_positive (hp x hx)) ha
  have hB : R₁.HasMat B := fun i j => h₁ ⟨(.inl i,.inr j),fun _ => rfl⟩
  have hC : R₁.HasMat C := fun i j => h₁ ⟨(.inr i,.inl j),fun _ => rfl⟩
  obtain ⟨R₂,h₂,E⟩ := hC.mul P hj hi hi
  obtain ⟨R₃,h₃,F⟩ := E.mul (hB.next h₂) hj hi hj
  have hD : R₃.HasMat D := fun i j => (h₁.trans (h₂.trans h₃)) ⟨(.inr i,.inr j),fun _ => rfl⟩
  obtain ⟨R₄,h₄,S⟩ := hD.op F .sub
  have hS : R₄.HasMat (fun x => schur (A x) (B x) (C x) (D x)) := S
  obtain ⟨R₅,h₅,Q⟩ := hS.invert (fun x hx => schur_positive (hp x hx)) hs
  have h₁₅ : R₁.Carries R₅ := h₂.trans (h₃.trans (h₄.trans h₅))
  obtain ⟨R₆,h₆,T⟩ := (P.next h₁₅).mul (hB.next h₁₅) hi hi hj
  obtain ⟨R₇,h₇,G⟩ := T.mul (Q.next h₆) hi hj hj
  have E₇ := E.next (h₃.trans (h₄.trans (h₅.trans (h₆.trans h₇))))
  obtain ⟨R₈,h₈,H⟩ := G.mul E₇ hi hj hi
  obtain ⟨R₉,h₉,K'⟩ := ((Q.next (h₆.trans (h₇.trans h₈)))).mul (E₇.next h₈) hj hj hi
  obtain ⟨R₁₀,h₁₀,Y⟩ := K'.neg
  obtain ⟨R₁₁,h₁₁,Z⟩ := (G.next (h₈.trans (h₉.trans h₁₀))).neg
  have h₅₁₁ : R₅.Carries R₁₁ := h₆.trans (h₇.trans (h₈.trans (h₉.trans (h₁₀.trans h₁₁))))
  obtain ⟨R₁₂,h₁₂,TL⟩ := (P.next (h₁₅.trans h₅₁₁)).op (H.next (h₉.trans (h₁₀.trans h₁₁))) .add
  let W := fun x => schur (A x) (B x) (C x) (D x)
  let L := fun x => C x * (A x)⁻¹
  let M := fun x => (A x)⁻¹ * B x * (W x)⁻¹
  let f := fun x => pack (fromBlocks ((A x)⁻¹ + M x * L x)
    (-(M x)) (-((W x)⁻¹ * L x)) (W x)⁻¹)
  have out : ∀ i, R₁₂.Has (fun x => f x i) := by
    rintro ⟨a|a,b|b⟩
    · exact TL a b
    · exact Z.next h₁₂ a b
    · exact Y.next (h₁₁.trans h₁₂) a b
    · exact Q.next (h₅₁₁.trans h₁₂) a b
  have hcost := R₁₂.out f out
  apply (hcost.mono _ le_rfl).congrOn
  · intro x hx i
    have he := schur_inverse (hp x hx)
    dsimp only [f,W,L,M]
    rw [← he]
    simp only [A,B,C,D,fromBlocks_toBlocks]
  · have e₁ := Nat.mul_le_mul hi hi
    have e₂ := Nat.mul_le_mul hi hj
    have e₃ := Nat.mul_le_mul hj hi
    have e₄ := Nat.mul_le_mul hj hj
    nlinarith

def invCost : ℕ → ℕ
  | 0 => 1
  | k+1 => 2*invCost k + 6*rectWork (2^k) (2^k) (2^k) + 4*2^k*2^k

theorem invert_small (k : ℕ) (h : Fintype.card I ≤ 2^k) : Inverts I (invCost k) := by
  induction k generalizing I with
  | zero => exact invert_one (by simpa using h)
  | succ k ih =>
    let a := min (Fintype.card I) (2^k)
    let b := Fintype.card I - a
    rw [pow_succ] at h
    have ha : Fintype.card (Fin a) ≤ 2^k := by simp [a]
    have hb : Fintype.card (Fin b) ≤ 2^k := by simp [b,a]; omega
    let e : (Fin a ⊕ Fin b) ≃ I := Fintype.equivOfCardEq (by simp [b,a])
    exact (Inverts.step ha hb (ih ha) (ih hb)).reindex e

def inversionCost (n : ℕ) := invCost (Nat.clog 2 n)

theorem ac_positive (n : ℕ) : Inverts (Fin n) (inversionCost n) :=
  invert_small _ (by rw [Fintype.card_fin]; exact Nat.le_pow_clog (by decide) _)

end MatrixComplexity.RidgePrediction
