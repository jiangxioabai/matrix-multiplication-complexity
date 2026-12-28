import MatrixComplexityLean.SeedThinBlend

/-! # An explicit family with uniform binary seeds and constant probabilities -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Thin
open Construction
open DeltaRule.RectangularRankPowerProgram Rates Real
variable {T A B D H V U Z X Y G K E W S J : ℝ} {f g h l v s : ℕ → ℕ}
    {e : ℕ → Setup} {C : Core}

theorem dyadic_cap (hn : 0 < n) : 2^Nat.clog 2 n ≤ 2*n := by
  cases h : Nat.clog 2 n with
  | zero => simp; omega
  | succ k =>
    have he := Nat.pow_lt_of_lt_clog (show k < Nat.clog 2 n by omega)
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ he.le

def seeds (K : ℝ) (n : ℕ) := 2^Nat.clog 2 (side K n+1)

def exampleShape (A K : ℝ) (n : ℕ) : Setup :=
  ⟨max n 1,side A n+1,max n 1,2*seeds K n,1,1/2,by omega,by omega,by omega,
    by unfold seeds; positivity,by norm_num,by norm_num,le_rfl⟩

theorem example_need (A K : ℝ) (n : ℕ) : (exampleShape A K n).need = seeds K n + 1 := by
  simp [Setup.need,Deck.threshold,exampleShape,← mul_assoc]

theorem with_one (hf : Grows f X) : Grows (fun n => f n+1) X := by
  apply hf.mono (hf.scale (show (0:ℝ) < 2 by norm_num))
  · exact Eventually.of_forall fun _ => by push_cast; linarith
  filter_upwards [growing_one hf] with n hn
  push_cast
  linarith

theorem example_proof (ha : 0 ≤ A) (hk : 0 ≤ K) :
    Shape (exampleShape A K) 1 A 1 K := by
  have hp : Grows (fun n => max n 1) 1 := by
    apply PowerGrowth.nat.mono PowerGrowth.nat
    · exact Eventually.of_forall fun _ => Nat.cast_le.mpr (le_max_left _ _)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [max_eq_left hn]
  have hs : Grows (seeds K) K := by
    have hh := with_one (side_growth hk)
    apply hh.mono (hh.scale (show (0:ℝ) < 2 by norm_num))
    · exact Eventually.of_forall fun _ => Nat.cast_le.mpr (Nat.le_pow_clog (by norm_num) _)
    exact Eventually.of_forall fun n => by
      unfold seeds
      exact_mod_cast dyadic_cap (show 0 < side K n+1 by omega)
  refine ⟨hp,with_one (side_growth ha),hp,?_,⟨K,NatUpper.scale 2 hs.upper⟩,
    ⟨1/2,by norm_num,Eventually.of_forall fun _ => by norm_num [exampleShape]⟩⟩
  simp_rw [example_need]
  exact with_one hs

theorem example_fair (A K : ℝ) (n : ℕ) : ∃ j, (exampleShape A K n).s = 2^j :=
  ⟨Nat.clog 2 (side K n+1)+1,(pow_succ' _ _).symm⟩

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
