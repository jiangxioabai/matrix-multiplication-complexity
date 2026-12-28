import MatrixComplexityLean.SeedHidden

/-! # Projection to the span of the real conormals over the germ field -/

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

theorem projector (W : SpaceV I) :
    ∃ P : MapV ℝ I I, (∀ z, P z ∈ W) ∧ ∀ x ∈ W, P x=x := by
  obtain ⟨V,hV⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  exact ⟨W.subtype.comp V, fun z => (V z).property, fun x hx =>
    congrArg Subtype.val (LinearMap.congr_fun hV (⟨x,hx⟩ : W))⟩

def liftProj (L : Lens ℝ K) (P : MapV ℝ I J) (z : I → K) :=
  ∑ i, z i • up L (P (basisV ℝ i))

theorem proj_entry (P : MapV ℝ I J) (z : I → K) (j : J) :
    liftProj L P z j = dp z (up L (adj P (basisV ℝ j))) := by
  simp [liftProj,Finset.sum_apply,dp,up,adj,basisV]

theorem proj_tame {W : SpaceV I} {z : I → K}
    (h : ∀ y ∈ perp W, L.Limited (dp z (up L y))) {P : MapV ℝ I I}
    (hp : ∀ x ∈ W, P x=x) : TameVec L (z-liftProj L P z) := by
  intro i
  have he : basisV ℝ i-adj P (basisV ℝ i) ∈ perp W := by
    intro w hw
    rw [dp_sub,dp_comm (adj P _),← adj_spec,hp _ hw,dp_comm,sub_self]
  have hh := h _ he
  have hs (x y : I → ℝ) : up L (x-y)=up L x-up L y := by ext; simp [up]
  rw [hs,up_basis,dp_diff,dp_basis,← proj_entry] at hh
  exact hh

end Singular

end MatrixComplexity.LimitedRandomness
