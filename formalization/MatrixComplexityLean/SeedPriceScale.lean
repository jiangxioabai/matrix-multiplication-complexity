import MatrixComplexityLean.SeedPriceGroupedTest
import MatrixComplexityLean.SeedCoinLogRate

/-! # Separating lists once the relative sampling slack dominates a subpolynomial factor -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Accounting
open Deck Geometry
open Construction DeltaRule.RectangularRankPowerProgram Real
variable {R Z t c η : ℝ}

theorem finite [NeZero s] (hn : 1 ≤ (n:ℝ)) (hη : 0 ≤ η) (hk : 0 < k)
    (hw : k ≤ threshold s η) (hZ : 0 < Z) (hs : (s:ℝ) ≤ Z*k)
    (ht : (n:ℝ)*n + t*k ≤ k) (h : 2*(Z*exp 1) < ((n:ℝ)^(1/2:ℝ))^t) :
    Fixed n s η := by
  let R := (n:ℝ)^(1/2:ℝ)
  have hr : 1 ≤ R := Real.one_le_rpow hn (by norm_num)
  have hl : 2*R ≤ (alphabet n:ℝ) := by
    rw [alphabet,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (side_ge _ _) (by norm_num)
  have hp := zero_lt_one.trans_le hr
  have hl' : 0 < (alphabet n:ℝ) := by linarith
  haveI : NeZero (alphabet n) := ⟨(Nat.cast_pos.mp hl').ne'⟩
  letI : DecidableEq (Fin n) := fun _ _ => Classical.propDecidable _
  have hT : Tests (weightPair (I:=Fin n) (J:=Fin n) (l:=alphabet n)) R := by
    intro v hv
    apply (anti_concentrate (l:=alphabet n) v hv).trans
    rw [div_le_div_iff₀ hl' hp,one_mul]
    exact hl
  have hb := condition (s:=n*n) (t:=t) hr hZ hk hs (by simpa only [Nat.cast_mul] using ht) h
  obtain ⟨f,hf⟩ := good (A:=Fin s) (k:=k) hr hT (by simpa [size] using hb)
  exact assemble hη hw f hf

theorem slack {g : ℕ → ℝ} (hg : Admissible g 0) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, 2*(g n*exp 1) < ((n:ℝ)^(1/2:ℝ))^t := by
  have hu := eventually_le_rpow_of_admissible (hg.scale
    (show 0 < 2*exp 1 by positivity)) (show 0 < t/4 by positivity)
  filter_upwards [hu,Rates.eventually_cast_one_lt] with n hh hn
  rw [zero_add] at hh
  rw [← Real.rpow_mul (by positivity)]
  apply lt_of_le_of_lt _ (Real.rpow_lt_rpow_of_exponent_lt hn
    (show t/4 < 1/2*t by linarith))
  linarith

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
