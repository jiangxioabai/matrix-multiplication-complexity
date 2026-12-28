import MatrixComplexityLean.SeedCoinBias
import MatrixComplexityLean.SeedCoinReading

/-! # Two short unbiased-bit decisions followed by one fresh uniform test -/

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

/-- Read the first tree to decide whether to test. On a miss, use
the second tree to decide between immediate acceptance and rejection.
The test uses a fresh uniform index. All bit costs include the selectors. -/
structure Plan (p d q : ℕ) where
  pick : Flip
  accept : Flip
  len : ℕ
  run : Deck (Fin (2^len)) ℝ p d q
  computes : ∀ i, Computes (realRules false) (run i)

namespace Plan
variable (P : Plan p d q)

def expectation (x : XYZ p d q → ℝ) (g : Bill → ℝ) :=
  P.pick.hit * (uniform _).expected (fun i => g (P.run i x))

def chance (x : XYZ p d q → ℝ) :=
  (1-P.pick.hit)*P.accept.hit + P.pick.hit*(uniform _).mass (Deck.accept P.run x)

def mean := P.pick.mean + (1-P.pick.hit)*P.accept.mean + P.pick.hit*P.len
def length := P.pick.length + max P.accept.length P.len

structure Valid (c ε : ℝ) : Prop where
  complete : ∀ x, Correct x → c ≤ P.chance x
  sound : ∀ x, ¬Correct x → P.chance x ≤ ε

def Limit (m n : ℕ) :=
  Budget P.run m ∧ ∀ i x, (P.run i x).work ≤ n

theorem bills {P : Plan p d q} (h : P.Limit m n) (x : XYZ p d q → ℝ) :
    P.expectation x (fun b => b.gates) ≤ P.pick.hit*m ∧
    P.expectation x (fun b => b.work) ≤ P.pick.hit*n :=
  ⟨mul_le_mul_of_nonneg_left (Law.upper _ (fun i => Nat.cast_le.mpr (h.1 i x))) P.pick.range.1,
    mul_le_mul_of_nonneg_left (Law.upper _ (fun i => Nat.cast_le.mpr (h.2 i x))) P.pick.range.1⟩
end Plan

structure Selector (a b : Flip) (c ε η : ℝ) (k : ℕ) : Prop where
  hit : a.hit ≤ c-ε+3*η
  lower : c ≤ (1-a.hit)*b.hit+a.hit
  upper : (1-a.hit)*b.hit+a.hit*η ≤ ε
  mean : a.mean+(1-a.hit)*b.mean ≤ 4
  left : a.length ≤ k
  right : b.length ≤ k

theorem choose_flip (he : 0 < η) (he' : 4*η ≤ ε) (hc : ε < c) (hc' : c ≤ 1)
    (hk : prob k ≤ η) : ∃ a b, Selector a b c ε η k := by
  obtain ⟨a,ha,hu,hm,hl⟩ := Flip.approx
    (x:=c-ε+2*η) (by linarith) (by linarith) hk
  have ht : 0 < 1-a.hit := by linarith
  have hv := sub_nonneg.mpr a.range.2
  obtain ⟨b,hb,hw,hm',hl'⟩ := Flip.approx
    (x:=(c-a.hit)/(1-a.hit)) (div_nonneg (by linarith) hv) ((div_le_one ht).mpr
    (by linarith)) hk
  refine ⟨a,b,by linarith,?_,?_,?_,hl,hl'⟩
  · linarith [(div_le_iff₀ ht).mp hb]
  · have hh := mul_le_mul_of_nonneg_left hw hv
    rw [mul_add,mul_div_cancel₀ _ ht.ne'] at hh
    linarith
  linarith [mul_le_mul_of_nonneg_left hm' hv,a.range.1]

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
