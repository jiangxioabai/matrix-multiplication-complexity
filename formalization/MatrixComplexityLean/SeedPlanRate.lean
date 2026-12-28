import MatrixComplexityLean.SeedExperiment

/-! # A single finite compression plan for each size -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Rates
open Deck Construction Real DeltaRule.RectangularRankPowerProgram

variable {F : Type} [RCLike F] {R : Rules F} {e : ℕ → Setup}
    {P D Q H X Y Z K G B : ℝ}
    {u : Use} {b : Risk}

theorem growing_nat {f : ℕ → ℕ} (h : Grows f X) : 0 ≤ X := by
  apply le_of_lowerBound_of_admissible (PowerGrowth.const (c:=1) zero_lt_one).lower
  exact h.upper.reduce (h.pos.mono fun _ ht => Nat.one_le_cast.mpr (Nat.cast_pos.mp ht))

theorem growing_one {f : ℕ → ℕ} (h : Grows f X) : ∀ᶠ n in atTop, 1 ≤ (f n:ℝ) :=
  h.pos.mono fun _ ht => Nat.one_le_cast.mpr (Nat.cast_pos.mp ht)

theorem Shape.hp (h : Shape e P D Q K) : 0 ≤ P := growing_nat h.p
theorem Shape.hd (h : Shape e P D Q K) : 0 ≤ D := growing_nat h.d
theorem Shape.hq (h : Shape e P D Q K) : 0 ≤ Q := growing_nat h.q
theorem Shape.hk (h : Shape e P D Q K) : 0 ≤ K := growing_nat h.k

theorem Shape.fits (h : Shape e P D Q K) : area P Q K ≤ P+Q :=
  max_le (add_nonneg h.hp h.hq) (sub_le_self _ h.hk)

theorem area_symm (P Q K : ℝ) : area P Q K = area Q P K := by unfold area; rw [add_comm]

theorem Shape.rev (h : Shape e P D Q K) :
    Grows (fun n => length (e n).q (e n).p (e n).need)
      (LimitedRandomness.cut Q P (area P Q K)) := by
  rw [area_symm]
  exact length_rate h.q h.p h.k


def Setup.rows (z : Setup) := length z.p z.q z.need
def Setup.cols (z : Setup) := length z.q z.p z.need
def Setup.rankWork (z : Setup) := rectWork z.rows z.d z.cols
def Setup.prepare (z : Setup) := encWork (pieces z.p z.q z.need * z.rows) z.d
  (pieces z.q z.p z.need * z.cols) (bits z.s)
def Setup.total (z : Setup) := z.prepare + z.rankWork + z.rows*z.cols

theorem prepare_one (R : Rules F) (z : Setup) : Perfect R z z.rankWork z.total := by
  let L := splitAt (padded z.hp z.hq z.hk).1
  let M := splitAt (padded z.hq z.hp z.hk).1
  have hk : pieces z.p z.q z.need * pieces z.q z.p z.need ≤ threshold (size (Fin z.s)) z.ε := by
    simpa [size,Setup.need] using pieces_fit z.hp z.hq z.hk
  simpa only [size,Fintype.card_fin] using!
    one_stage L M z.he (z.hc.trans_le z.one) hk (fast_provided R (rectWork_spec z.rows z.d z.cols))

def compression (P D Q K : ℝ) := optimum P D Q (area P Q K)

theorem Shape.gate_rate (h : Shape e P D Q K) :
    NatUpper (fun n => (e n).rankWork) (compression P D Q K) :=
  product_rate (p:=fun n => (e n).rows) (d:=fun n => (e n).d) (q:=fun n => (e n).cols)
    (length_rate h.p h.q h.k).upper h.d.upper h.rev.upper
    (cut_pos h.hp (le_max_left _ _)) h.hd (cut_pos h.hq (le_max_left _ _))

end Rates

end Machines

end MatrixComplexity.LimitedRandomness
