import MatrixComplexityLean.SeedSection
import MatrixComplexityLean.SeedMovingSpace

/-! # Persistence of the support under changes in the unmasked blocks -/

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

variable {U : Set (XY p d q → ℝ)}
variable {W H : SpaceV (Zed p q)} {S T : Finset (Fin d)} {k : Fin d}
  {u v : XY p d q → ℝ} {L : MapV ℝ (XYZ p d q) I}


def flatOn (L : MapV ℝ (XYZ p d q) I) (U : Set (XY p d q → ℝ)) :=
  ∀ v ∈ U, ∀ᶠ x in 𝓝 v, linearSize (pull L x) ≤ linearSize (pull L v)

theorem moving_sec (ho : IsOpen U) (hr : flatOn L U) (u : XY p d q → ℝ) :
    sectionSpace L U S u ≤ moving (sectionSpace L U S) u := by
  apply sec_le
  intro v hv he
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨f,hf,hk⟩ := section_ker (pull_cont L) (hr v hv) ha
  let t := fun x => x-u+v
  have ht : Tendsto t (𝓝 u) (𝓝 v) := by
    simpa [t] using (show Continuous t by unfold t; fun_prop).tendsto u
  let A := adj (window L)
  refine ⟨fun x => A (f (t x)),(A.continuous_of_finiteDimensional.tendsto a).comp
    (hf.comp ht),?_⟩
  filter_upwards [ht.eventually hk,ht.eventually (ho.mem_nhds hv)] with x hx hm
  have hs : same S x (t x) := fun i hi => by simp [t,he i hi]
  exact sec_mem hm hs (show A (f (t x)) ∈ normals L (t x) from ⟨_,hx,rfl⟩)

theorem sec_lower (ho : IsOpen U) (hr : flatOn L U) (u : XY p d q → ℝ) :
    ∀ᶠ x in 𝓝 u, width (sectionSpace L U S u) ≤ width (sectionSpace L U S x) :=
  moving_width (moving_sec ho hr u)

end Geometry

end MatrixComplexity.LimitedRandomness
