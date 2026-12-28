import MatrixComplexityLean.SeedMatching

/-! # Theorem 3.1 including both risk measures and the deterministic comparison -/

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

def alpha (K : ℝ) := max 0 (1-K/2)

theorem square_formula (h : 0 ≤ K) : compression 1 D 1 K = rankOmega (alpha K) D (alpha K) := by
  have h1 : LimitedRandomness.cut 1 1 (area 1 1 K) = alpha K := by
    unfold LimitedRandomness.cut area alpha
    simp only [max_def,min_def]
    split_ifs <;> linarith
  rw [compression,optimum,h1]

theorem square_input (hd : D ≤ 1) : input 1 D 1 = 2 := by
  unfold input
  rw [max_eq_right (max_le (by linarith) (by linarith))]
  norm_num

theorem square (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (h : Shape e 1 1 1 K) :
    Exact (realRules false) e (rankOmega (alpha K) 1 (alpha K))
      (max 2 (rankOmega (alpha K) 1 (alpha K))) := by
  have he := rectangular_real hardy top h (.inl (min_le_left _ _))
  rwa [square_formula h.hk,square_input le_rfl] at he

theorem alpha_cap (h : 0 ≤ K) : alpha K ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

theorem interpolate (h : 0 ≤ K) :
    1 + alpha K ≤ rankOmega (alpha K) 1 (alpha K) ∧
    rankOmega (alpha K) 1 (alpha K) ≤ alpha K * rankOmega 1 1 1 + (1-alpha K) := by
  have ha : 0 ≤ alpha K := le_max_left _ _
  have hb := sub_nonneg.mpr (alpha_cap h)
  refine ⟨(omega_pairs ha zero_le_one ha).2.1,?_⟩
  have hl := omega_le_of_upper (weighted_entrywise (le_refl 0) zero_le_one (le_refl 0))
  norm_num at hl
  have ht := omega_convex zero_le_one zero_le_one zero_le_one
    (le_refl 0) zero_le_one (le_refl 0) ha hb
  simp only [mul_zero,mul_one,add_zero,add_sub_cancel] at ht
  simpa using ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left hl hb) _)

theorem strict (h : 0 < K) :
    max 2 (rankOmega (alpha K) 1 (alpha K)) < rankOmega 1 1 1 ↔ 2 < rankOmega 1 1 1 := by
  rw [max_lt_iff]
  refine and_iff_left_of_imp fun h₂ => (interpolate h.le).2.trans_lt ?_
  have ht : alpha K < 1 := max_lt zero_lt_one (by linarith)
  nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < rankOmega 1 1 1-1 by linarith)]

theorem linear_gate (h : 0 ≤ K) :
    rankOmega (alpha K) 1 (alpha K) = 1 ↔ 2 ≤ K := by
  have hh := interpolate h
  constructor
  · intro he
    linarith [hh.1,show 1-K/2 ≤ alpha K from le_max_right _ _]
  intro he
  rw [show alpha K = 0 from max_eq_left (by linarith)] at *
  linarith [hh.1,hh.2]

end Rates

end Machines

end MatrixComplexity.LimitedRandomness
