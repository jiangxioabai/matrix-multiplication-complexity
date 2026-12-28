import MatrixComplexityLean.SeedThinSlopes
import MatrixComplexityLean.SeedThinFlat

/-! # All nonlinear gates in the two tests -/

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

namespace Scales
variable (H₀ : Scales e C l s v A K Y B D ε)
include H₀

theorem smallCount :
    NatUpper (fun n => C.u (l n) (s n) * v n) (bound A K Y B D+15*ε) :=
  (H₀.u.mul H₀.small).weaken (by linarith [H₀.slack,H₀.regime.covers.small])

theorem outCount :
    NatUpper (fun n => C.u (l n) (s n) * C.u (l n) (s n)) (bound A K Y B D+15*ε) :=
  (H₀.u.mul H₀.u).weaken (by linarith [H₀.slack,H₀.regime.covers.square])

theorem longCount :
    NatUpper (fun n => C.a^l n * (C.d (l n) (v n) * C.u (l n) (s n)))
      (bound A K Y B D+15*ε) :=
  (H₀.a.mul (H₀.d.mul H₀.u)).weaken (by linarith [H₀.slack,H₀.regime.covers.long])

theorem dotCount :
    NatUpper (fun n => v n * (C.a^l n * C.d (l n) (v n))) (bound A K Y B D+15*ε) :=
  (H₀.small.mul H₀.factor).weaken (by linarith [H₀.slack,H₀.regime.covers.dot])

theorem edgeCount : NatUpper (fun n => s n*s n) (bound A K Y B D+15*ε) :=
  (H₀.outer.mul H₀.outer).weaken (by linarith [H₀.slack,H₀.regime.covers.outer])

theorem midCount : NatUpper (fun n => C.d (l n) (v n)*C.d (l n) (v n))
    (bound A K Y B D+15*ε) :=
  (H₀.d.mul H₀.d).weaken (by linarith [H₀.slack,H₀.regime.covers.mid])

theorem nonlinear :
    NatUpper (fun n => C.g (l n) (s n) (v n)) (bound A K Y B D+15*ε) := by
  have hs := (H₀.small.mul H₀.u).weaken
    (show _ ≤ bound A K Y B D+15*ε by linarith [H₀.slack,H₀.regime.covers.small])
  have h₁ := (H₀.edgeCount.add ((H₀.gram.add H₀.gram).add H₀.midCount))
  have h₂ := ((H₀.smallCount.times H₀.palette).add (hs.times H₀.palette)).add
    ((H₀.outCount.times H₀.palette).add (H₀.longCount.times H₀.palette))
  exact h₁.add (h₂.add ((H₀.main.add H₀.outCount).add
    ((H₀.extra.add H₀.extra).add H₀.dotCount)))

end Scales

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
