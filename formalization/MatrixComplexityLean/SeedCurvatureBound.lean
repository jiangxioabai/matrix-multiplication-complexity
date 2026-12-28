import MatrixComplexityLean.SeedCurvature

/-! # Rank control from bounded observations on the annihilator -/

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

namespace Singular

open Geometry

variable {L : Lens ℝ K}

theorem up_cross (L : Lens ℝ K) (a b : XY p d q → ℝ) :
    up L (prod2 a b) = prod2 (up L a) (up L b) := by
  funext i; simp [prod2,up]

theorem tame_cross (L : Lens ℝ K) (i j : XY p d q) :
    TameVec L (prod2 (basisV K i) (basisV K j)) := by
  rw [← up_basis L,← up_basis L j,← up_cross]
  exact fun i => (L.near_lift _).limited

theorem curvature_bound [CharZero K] {W : SpaceV (Zed p q)}
    (h : ∀ w ∈ W, rankOne w) {g : Zed p q → K} (hg : ∀ z ∈ perp W, L.Limited (dp g (up L z)))
    {H : MapV K (XY p d q) (XY p d q)}
    (he : ∀ i j, L.Limited (H (basisV K i) j - dp (prod2 (basisV K i) (basisV K j)) g)) :
    L.count H ≤ 2*d := by
  obtain ⟨P,hp,hw⟩ := projector W
  refine le_trans (bounded_diff ?_) (curvature_rank (liftProj L P g) (minor_proj L h hp g))
  intro i j
  rw [curvature_at]
  have ha := proj_tame hg hw
  have hh : L.Limited (dp (prod2 (basisV K i) (basisV K j)) (g-liftProj L P g)) :=
    limited_sum _ fun r => (tame_cross L i j r).mul (ha r)
  rw [dp_diff] at hh
  simpa only [sub_add_sub_cancel] using (he i j).add hh

end Singular

end MatrixComplexity.LimitedRandomness
