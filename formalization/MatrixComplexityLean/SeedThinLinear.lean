import MatrixComplexityLean.SeedThinSlopes
import MatrixComplexityLean.SeedThinFlat

/-! # Pricing the linear forms including multiplicity and coefficient bits -/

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

theorem form_rate (hf : NatUpper f X) (hg : NatUpper g Y)
    (hk : NatUpper s 0) (hl : NatUpper l 0) (hy : 0 ≤ Y) :
    NatUpper (fun n => f n * formWork (s n) (g n) (l n)) (X+Y) :=
  hf.mul (hk.pre (((hg.times ((hl.scale 2).add (NatUpper.const 1))).add
    ((NatUpper.const 1).weaken hy)).add ((NatUpper.const 1).weaken hy)))

namespace Scales
variable (H₀ : Scales e C l s v A K Y B D ε)
include H₀

theorem digit_rate (j : ℕ) : NatUpper (fun n => (digitBook j (l n)).bitsAt (bits (e n).s)) 0 := by
  obtain ⟨_,h⟩ := H₀.poly
  exact ((((((bits_rate h).add (NatUpper.const j)).add (NatUpper.const 1)).right j).add
    (NatUpper.const 1)).times H₀.depth).add (NatUpper.const 1)

theorem length_rate : NatUpper (fun n => bits (C.r^l n) +
    (digitBook C.r (l n)).bitsAt (bits (e n).s)) 0 := by
  obtain ⟨_,h⟩ := H₀.rank
  exact (bits_rate h).add (H₀.digit_rate _)

theorem linear : NatUpper (fun n =>
    linearW (C.a^l n) (C.b^l n) (C.d (l n) (v n)) (C.u (l n) (s n)) (v n)
      (C.palette (l n)) (bits (C.r^l n)+(digitBook C.r (l n)).bitsAt (bits (e n).s)))
    (2+15*ε) := by
  have h := H₀.regime
  have he := H₀.slack
  have ha := h.b
  have hb := h.c
  have f := H₀.palette
  have t := H₀.length_rate
  refine NatUpper.add (NatUpper.add ?_ ?_) (NatUpper.add ?_ ?_)
  · exact (form_rate (H₀.u.mul H₀.small) (H₀.a.mul H₀.b) f t
      (by positivity)).weaken (by linarith [h.lt,h.top])
  · exact (form_rate (H₀.small.mul H₀.u) (H₀.b.mul H₀.a) f t
      (by positivity)).weaken (by linarith [h.lt,h.top])
  · exact (form_rate (H₀.u.mul H₀.u) (H₀.a.mul H₀.a) f t
      (by positivity)).weaken (by linarith [h.top])
  · exact (form_rate (H₀.a.mul (H₀.d.mul H₀.u)) H₀.a f t
      (by positivity)).weaken (by linarith [h.covers.fit,h.top])

end Scales

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
