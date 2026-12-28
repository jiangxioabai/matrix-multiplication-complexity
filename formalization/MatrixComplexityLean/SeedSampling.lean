import MatrixComplexityLean.SeedBundle

/-! # A pointwise verifier with a prescribed finite probability law -/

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


open Deck

variable [Fintype A] [Nonempty A] {w : Law A} {c ε : ℝ}

theorem build (R : Rules F) (L : Split p a r) (M : Split q b s)
    (hk : 0 < k) (hf : Fast R r d s m n)
    (hc : Criterion w c ε (target a b k)) :
    ∃ D : Deck A F p d q, Valid R D w c ε ∧ Budget D (k*m) ∧
      ∀ i x, (D i x).work ≤ cost (a*r) d (b*s) (bits (size (A × Fin k))) r s k n := by
  haveI : NeZero k := ⟨hk.ne'⟩
  obtain ⟨N⟩ := has_nodes (A × Fin k)
  obtain ⟨T,ht,hc⟩ := hc
  let G (i : A) (x : XYZ p d q → F) := i ∈ T ∧ passes L M N i x
  have h (i : A) : Checks R (k*m)
      (cost (a*r) d (b*s) (bits (size (A × Fin k))) r s k n) (G i) := by
    by_cases hi : i ∈ T
    · simp only [G,hi,true_and]; exact verify L M N i hf
    simp only [G,hi,false_and]; exact reject R
  choose D hd he using h
  refine ⟨D,⟨hd,?_,?_⟩,fun i x => (he i x).2.1,fun i x => (he i x).2.2⟩

  · intro x hx
    apply ht.trans
    apply w.mono
    intro i hi
    rw [Deck.mem,(he i x).1]
    exact ⟨hi,passes_correct _ _ _ _ hx⟩
  intro x hx
  have hy (i) (hi : i ∈ accept D x) : G i x := (he i x).1.mp ((Deck.mem _ _).mp hi)
  apply hc _ (fun i hi => (hy i hi).1)
  by_contra! hh
  exact hx (detects L M N _ (fun i hi => (hy i hi).2) ((target_le hk).mp hh))

theorem first_upper (R : Rules F) (hd : 0 < d) (hl : d ≤ m) (hm : m ≤ 2*d)
    (hc : Criterion w c ε (target p q (rateAt d m))) :
    ∃ D : Deck A F p d q, Valid R D w c ε ∧ Budget D m := by
  have hk : 0 < rateAt d m := by unfold rateAt; split <;> decide
  obtain ⟨D,hv,hb,_⟩ := build R (splitAt (show p ≤ p*1 by simp))
    (splitAt (show q ≤ q*1 by simp)) hk (dot_fast R d) hc
  have ht : rateAt d m * d ≤ m := by unfold rateAt; split <;> omega
  exact ⟨D,hv,fun i x => (hb i x).trans ht⟩

end Construction

end Machines

end MatrixComplexity.LimitedRandomness
