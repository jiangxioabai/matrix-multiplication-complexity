import MatrixComplexityLean.SeedThinFinite
import MatrixComplexityLean.SeedThinSpectrum
import MatrixComplexityLean.SeedSquare

/-! # Instantiating all matrix shapes from a fixed base algorithm -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p q n m k l s a b c v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Thin
open Construction
open DeltaRule.RectangularRankPowerProgram Rates

structure Core where
  t : ℕ
  a : ℕ
  b : ℕ
  z : ℕ

namespace Core

variable (H : Core) (l s v : ℕ)
def r := rectRank H.a H.b H.a
def modes := groups H.a H.b H.r
def palette := (l+1)^H.modes
def u := H.z^l*s
def d := H.b^l*v
def low := H.a^l*H.u l s
def total := H.t^l*H.low l s
def normReq := (2*H.t+1)^2*(2*(H.a*H.z)+1)^2
def innerReq := (2*H.t+1)^2*(3*H.r+1)

def gram := rectWork (H.d l v) s (H.d l v)
def main := rectWork (H.u l s) v (H.u l s)
def extra := rectWork v (H.u l s) (H.a^l*H.d l v)

def g := gates (H.a^l) (H.d l v) s (H.u l s) v (H.palette l)
  (H.gram l s v) (H.main l s v) (H.extra l s v)

def cost (j : ℕ) := count (digitBook H.t l) (digitBook (H.a*H.z) l) (digitBook H.r l)
  j j j (H.low l s) (H.d l v) (H.a^l) (H.b^l) s (H.u l s) v (H.palette l)
  (H.gram l s v) (H.main l s v) (H.extra l s v)

theorem low_eq : H.low l s = (H.a*H.z)^l*s := by simp [low,u,mul_pow,Nat.mul_assoc]

theorem solve (ρ : Rules ℝ) (e : Setup)
    (hp : e.p ≤ H.total l s) (hq : e.q ≤ H.total l s)
    (hd : e.d ≤ H.d l v) (hn : H.normReq^l ≤ e.need) (hi : H.innerReq^l ≤ e.need) :
    System ρ (Fin e.s) e.p e.d e.q (H.g l s v) (H.cost l s v (bits e.s)) e.ε := by
  obtain ⟨C⟩ := rectRank_spec H.a H.b H.a
  let F : Layout (H.low l s) ((H.a*H.z)^l) s :=
    finProdFinEquiv.trans (finCongr (H.low_eq l s).symm)
  have ho : (digitBook H.t l).capacity 2 ^2 * (digitBook (H.a*H.z) l).capacity 2 ^2 ≤
      Deck.threshold (size (Fin e.s)) e.ε := by
    simpa [digitBook,Book.capacity,size,normReq,Setup.need,mul_pow,← pow_mul,Nat.mul_comm 2 l]
      using hn
  have hj : (digitBook H.t l).capacity 2 ^2 * (digitBook H.r l).capacity 3 ≤
      Deck.threshold (size (Fin e.s)) e.ε := by
    simpa [digitBook,Book.capacity,size,innerReq,Setup.need,mul_pow,← pow_mul,Nat.mul_comm 2 l]
      using hi
  simpa only [size,Fintype.card_fin] using!
    finite (digitBook H.t l) (digitBook (H.a*H.z) l) (digitBook H.r l) (powered C l)
      finProdFinEquiv F finProdFinEquiv finProdFinEquiv hp hd hq ho hj (power_few C l)
      (fast_provided ρ (rectWork_spec _ _ _)) (fast_provided ρ (rectWork_spec _ _ _))
      (fast_provided ρ (rectWork_spec _ _ _))

end Core

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
