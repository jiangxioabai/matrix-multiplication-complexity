import MatrixComplexityLean.SeedCoinDirect
import MatrixComplexityLean.SeedCoinFirstPrice

/-! # Theorem E.2 for variable error, completeness and all budgets in the interval -/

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

theorem first_interval (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hp : 0 < p) (hd : 0 < d) (hq : 0 < q) (hs : 16 ≤ p*q)
    (hl : d ≤ m) (hm : m ≤ 2*d)
    (he : 0 < ε) (hc : ε < c) (hc' : c ≤ 1) :
    (∀ {A : Type} [Countable A] (P : Tape A p d q), P.Valid c ε →
      P.Limit P.gates m → ∀ B, P.Mean P.depth B → (c-ε)*price (p*q) ε-3 ≤ B) ∧
    ∃ (P : Plan p d q) (n : ℕ), P.Valid c ε ∧ P.Limit m n ∧ P.mean ≤ (c-ε)*price (p*q) ε+13 := by
  constructor
  · intro A _ P h hb B hB
    exact Tape.first_lower h hardy top hp hd hq hs
      (fun x i hi => (hb x i hi).trans (by exact_mod_cast hm)) he hc hc' hB
  have hx : (1:ℝ) ≤ (p:ℝ)*q := by exact_mod_cast (show 1 ≤ p*q by omega)
  have hη := tolerance_pos (p*q) he
  obtain ⟨n,hn⟩ := Flat.scalar hd hη (by linarith [tolerance_le (p*q) he]) (toll hx he).2.2
  obtain ⟨P,hP,hb,_,hu,_⟩ := deploy hn hx he hc hc'
  exact ⟨P,n,hP,⟨fun i x => (hb.1 i x).trans hl,hb.2⟩,hu⟩

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
