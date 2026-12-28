import MatrixComplexityLean.SeedCoinLottery

/-! # Lifting a bounded, perfectly complete test to a fair-bit plan -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Coin
open Deck Construction Rates Real
variable {a b c t u x y z η B D E G H J K M S T U V W X Y Z : ℝ}
    {s t₀ : Finset A} {f : A → ℕ}

def Flat (p d q j m n : ℕ) (η : ℝ) :=
  ∃ D : Deck (Fin (2^j)) ℝ p d q, Deck.Valid (realRules false) D (uniform _) 1 η ∧
    Budget D m ∧ ∀ i x, (D i x).work ≤ n

theorem Flat.promote (h : Flat p d q j m n η) (he : 0 < η) (he' : 4*η ≤ ε)
    (hc : ε < c) (hc' : c ≤ 1) (hk : prob k ≤ η) (hh : k ≤ j) :
    ∃ P : Plan p d q, P.Valid c ε ∧ P.Limit m n ∧ P.pick.hit ≤ c-ε+3*η ∧
      P.mean ≤ 4+(c-ε+3*η)*j ∧ P.length ≤ k+j := by
  obtain ⟨a,b,hs⟩ := choose_flip he he' hc hc' hk
  obtain ⟨D,hD,hg,hw⟩ := h
  let P : Plan p d q := ⟨a,b,j,D,hD.computes⟩
  refine ⟨P,⟨?_,?_⟩,⟨hg,hw⟩,hs.hit,add_le_add hs.mean
    (mul_le_mul_of_nonneg_right hs.hit (by positivity)),Nat.add_le_add hs.left
      (max_le (hs.right.trans hh) le_rfl)⟩
  · intro x hx
    have hh' := mul_le_mul_of_nonneg_left (hD.complete x hx) a.range.1
    rw [mul_one] at hh'
    exact hs.lower.trans (add_le_add_right hh' _)
  intro x hx
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (hD.sound x hx) a.range.1)
    _).trans hs.upper

theorem Flat.scalar (hd : 0 < d) (he : 0 < η) (hu : η < 1) (hh : (p:ℝ)*q ≤ η*2^j) :
    ∃ n, Flat p d q j d n η := by
  have hc : p*q ≤ threshold (size (Fin (2^j))) η := by
    rw [threshold,size,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    apply le_trans _ (Nat.le_succ _)
    apply Nat.le_floor
    simpa only [Nat.cast_mul] using hh
  obtain ⟨D,hD,hg,hw⟩ := one_stage (R:=realRules false)
    (splitAt (show p ≤ p*1 by simp)) (splitAt (show q ≤ q*1 by simp)) he.le hu hc
    (dot_fast _ d)
  exact ⟨_,_,hD,hg,hw⟩

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
