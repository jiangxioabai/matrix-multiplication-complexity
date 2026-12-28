import MatrixComplexityLean.SeedAreaRate

/-! # Padding to a slightly larger shape and absorbing the bit length of a polynomial seed -/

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

variable {P D Q H X Y Z K G : ℝ} {f g j t : ℕ → ℝ}
variable {p d q k s : ℕ → ℕ}

theorem product_rate (hp : NatUpper p P) (hd : NatUpper d D) (hq : NatUpper q Q)
    (hx : 0 ≤ P) (hy : 0 ≤ D) (hz : 0 ≤ Q) :
    NatUpper (fun n => rectWork (p n) (d n) (q n)) (rankOmega P D Q) := by
  intro ε he
  let δ := ε/6
  have ht : 0 < δ := by unfold δ; positivity
  have hw := weighted_work_upper (add_nonneg hx ht.le) (add_nonneg hy ht.le)
    (add_nonneg hz ht.le)
  have hu := shift_bound hx hy hz (le_refl (P+δ)) (le_refl (D+δ)) (le_refl (Q+δ)) ht.le
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [eventually_le_rpow_of_admissible hp ht,eventually_le_rpow_of_admissible hd ht,
    eventually_le_rpow_of_admissible hq ht,eventually_le_rpow_of_admissible hw ht,
    eventually_cast_one_lt] with n hp hd hq hw hn
  rw [one_mul]
  refine le_trans ?_ (hw.trans (Real.rpow_le_rpow_of_exponent_le hn.le ?_))
  · exact Nat.cast_le.mpr (rectWork_mono (Nat.cast_le.mp (hp.trans (side_ge _ _)))
      (Nat.cast_le.mp (hd.trans (side_ge _ _))) (Nat.cast_le.mp (hq.trans (side_ge _ _))))
  dsimp [δ] at *
  linarith


theorem bits_rate (h : NatUpper s K) : NatUpper (fun n => bits (s n)) 0 := by
  let e := max K 0+1
  have he : 0 < e := by unfold e; linarith [le_max_right K 0]
  have hw := NatUpper.digits_of (f:=side e) (side_growth he.le) he
  apply (hw.add (NatUpper.const 1)).reduce
  filter_upwards [eventually_le_rpow_of_admissible (h.scale 2) zero_lt_one,
    eventually_cast_one_lt] with n hn hn'
  have hs : 2*s n ≤ side e n :=
    Nat.cast_le.mp (hn.trans ((rpow_le_rpow_of_exponent_le hn'.le
      (add_le_add_left (le_max_left K 0) 1)).trans (side_ge e n)))
  rw [bits,Nat.log2_eq_log_two]
  exact Nat.add_le_add_right ((Nat.log_le_clog _ _).trans (Nat.clog_mono_right _ (by omega))) _

def input (P D Q : ℝ) := max (max (P+D) (D+Q)) (P+Q)

theorem encode_rate {l : ℕ → ℕ} (hp : NatUpper p P) (hd : NatUpper d D) (hq : NatUpper q Q)
    (hl : NatUpper l 0) :
    NatUpper (fun n => encWork (p n) (d n) (q n) (l n)) (input P D Q) := by
  have hw : NatUpper (fun n => Deck.entries (p n) (d n) (q n)) (input P D Q) :=
    (((hp.mul hd).weaken ((le_max_left _ _).trans (le_max_left _ _))).add
      ((hd.mul hq).weaken ((le_max_right _ _).trans (le_max_left _ _)))).add
      ((hp.mul hq).weaken (le_max_right _ _))
  exact hw.times ((hl.scale 4).add (NatUpper.const 1))

end Rates

end Machines

end MatrixComplexity.LimitedRandomness
