import MatrixComplexityLean.SeedSampling

/-! # Exact seed thresholds, including the two-test endpoint of Theorem C.3 -/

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

def Possible (w : Law A) (c ε : ℝ) (p d q m : ℕ) :=
  ∃ D : Deck A ℝ p d q, Valid (realRules false) D w c ε ∧ Budget D m

def PossibleOnAccept (w : Law A) (c ε : ℝ) (p d q m : ℕ) :=
  ∃ D : Deck A ℝ p d q, Valid (realRules true) D w c ε ∧ AcceptBudget D m

theorem exact_weighted (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) (hl : d ≤ m) (hm : m ≤ 2*d) :
    (Possible w c ε p d q m ↔ Criterion w c ε (target p q (rateAt d m))) ∧
    (PossibleOnAccept w c ε p d q m ↔ Criterion w c ε (target p q (rateAt d m))) := by
  constructor
  · exact ⟨fun ⟨_,h,hb⟩ => needs hardy top hp hd hq hm rfl h hb.accepted,
      first_upper _ hd hl hm⟩
  refine ⟨fun ⟨_,h,hb⟩ => needs hardy top hp hd hq hm rfl h hb,fun h => ?_⟩
  obtain ⟨D,hD,hb⟩ := first_upper (realRules true) hd hl hm h
  exact ⟨D,hD,hb.accepted⟩

theorem exact_uniform (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) (hl : d ≤ m) (hm : m ≤ 2*d)
    (hε : 0 ≤ ε) (hc : ε < c) (hc' : c ≤ 1) :
    (Possible (uniform A) c ε p d q m ↔
      (if m=2*d then ⌈(p:ℝ)*q/2⌉₊ else p*q) ≤ threshold (size A) ε) ∧
    (PossibleOnAccept (uniform A) c ε p d q m ↔
      (if m=2*d then ⌈(p:ℝ)*q/2⌉₊ else p*q) ≤ threshold (size A) ε) := by
  have he := exact_weighted (w:=uniform A) (c:=c) (ε:=ε) hardy top hp hd hq hl hm
  rw [criterion_uniform hε hc hc'] at he
  split
  · subst m; rwa [endpoint] at he
  · rwa [below (lt_of_le_of_ne hm ‹_›)] at he

end Construction

end Machines

end MatrixComplexity.LimitedRandomness
