import MatrixComplexityLean.SeedTwoMeasurements
import MatrixComplexityLean.SeedOneSided
import MatrixComplexityLean.SeedPencilSize

/-! # From a pair of measurement coordinates to an admissible error subspace -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Geometry

namespace Double

open Straight
variable {T : Type} [Fintype T] (S : Straight ℝ (XYZ p d q) T m)
    (u : XY p d q → ℝ)
local notation "ι" => RingHom.id ℝ

local notation "ℜ" => Records m T
local notation "Λ" => S.record ι
local notation "J₀" => base (jacobian u)
local notation "φ" => S.forward ι realOps (graphPoint u)
local notation "y₀" => S.run ι realOps (graphPoint u)

theorem paired_room (E : MapV ℝ (Fin 2) (Fin p)) (F : MapV ℝ (Fin 2) (Fin q))
    (h : ∀ᶠ x in 𝓝 u, holds S x)
    (he : limitedPair (rowsP Λ u E) (colsR Λ u F) (adj (window Λ))) : room S u 2 := by
  obtain ⟨a,b,he⟩ := he
  rcases he with he|he
  · let A := base (0 : MapV ℝ (Fin p × Fin d) (Fin d × Fin q))
    have ha (x) : prodVal (A x) = 0 := by ext; simp [prodVal,A,base,merge]
    exact ⟨_,two_measures _ _ a b (fun w hw => he w (kills_left E hw)),
      sweep_space S u A ha h⟩
  let A := zz (Fin p × Fin d) ℝ (Fin d × Fin q)
  have ha (x) : prodVal (A x) = 0 := by ext; simp [prodVal,A,zz,merge]
  exact ⟨_,two_measures _ _ a b (fun w hw => he w (kills_right F hw)),
    sweep_space S u A ha h⟩

end Double

end Geometry

end MatrixComplexity.LimitedRandomness
