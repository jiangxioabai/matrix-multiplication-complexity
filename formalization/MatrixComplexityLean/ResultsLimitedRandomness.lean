import MatrixComplexityLean.SeedFairSquare
import MatrixComplexityLean.SeedPriceSharp
import MatrixComplexityLean.SeedThinFields
import MatrixComplexityLean.SeedWindowOptimum

/-! # Verifying Matrix Products with Limited Randomness

The central square statement is `square`. The declarations below expose
the two resources separately, keeping the worst-case and worst-input
mean quantifiers. The other entry points are listed by PDF page in
the coverage table. `Shape` uses the exponent of the certification
threshold. See `square_fixed_bits` for the fair-bit formulation.
-/

noncomputable section
namespace MatrixComplexity.LimitedRandomness.Machines.Rates

open DeltaRule

variable {e : ℕ → Setup} {K : ℝ}

theorem square_nonlinear (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (h : Shape e 1 1 1 K) (b : Risk) (X : ℝ) :
    Achievable (realRules false) e .gates b X ↔ rankOmega (alpha K) 1 (alpha K) ≤ X :=
  (square hardy top h).nonlinear b X

theorem square_total (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (h : Shape e 1 1 1 K) (b : Risk) (X : ℝ) :
    Achievable (realRules false) e .work b X ↔ max 2 (rankOmega (alpha K) 1 (alpha K)) ≤ X :=
  (square hardy top h).total b X

end MatrixComplexity.LimitedRandomness.Machines.Rates
