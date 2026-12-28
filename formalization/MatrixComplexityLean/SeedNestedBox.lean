import MatrixComplexityLean.SeedPlateau
import MatrixComplexityLean.SeedSecWidth
import MatrixComplexityLean.SeedRemoval

/-! # Choosing one box simultaneously for all projections and all traces -/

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

structure Nested (L : MapV ℝ (XYZ p d q) I) (U V : Set (XY p d q → ℝ)) : Prop where
  inside : V ⊆ U
  outer : IsOpen U
  inner : IsOpen V
  box : Box V
  ranks : ∀ S, ∀ u ∈ U, ∀ v ∈ U, linearSize (cut L S u) = linearSize (cut L S v)
  widths : ∀ S, ∀ u ∈ V, ∀ v ∈ V,
    width (sectionSpace L U S u) = width (sectionSpace L U S v)

variable {U : Set (XY p d q → ℝ)}
variable {W H : SpaceV (Zed p q)} {S T : Finset (Fin d)} {k : Fin d}
  {u v : XY p d q → ℝ} {L : MapV ℝ (XYZ p d q) I}
variable {V : Set (XY p d q → ℝ)}


theorem Nested.flat (c : Nested L U V) : flatOn L U := by
  intro x hx
  filter_upwards [c.outer.mem_nhds hx] with y hy
  simpa only [cut_empty] using (c.ranks ∅ y hy x hx).le

theorem limits (W : SpaceV (Zed p q)) : widthOf (cols W) ≤ p ∧ widthOf (rows W) ≤ q :=
  ⟨by simpa [widthOf] using (cols W).finrank_le,by simpa [widthOf] using (rows W).finrank_le⟩

theorem common_box {T : A → Type} [∀ i, Fintype (T i)]
    (M : (i : A) → MapV ℝ (XYZ p d q) (T i))
    (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ R V, R ⊆ U ∧ V.Nonempty ∧ IsOpen V ∧ V ⊆ R ∧ ∀ i, Nested (M i) R V := by
  let f := fun a : A × Finset (Fin d) => fun u => linearSize (cut (M a.1) a.2 u)
  have h1 (a u) : f a u ≤ size (XY p d q) := by
    simpa [size] using (LinearMap.range (cut (M a.1) a.2 u)).finrank_le
  have h2 (a u) : ∀ᶠ x in 𝓝 u, f a u ≤ f a x := by
    obtain ⟨G,hG⟩ := chart (cut_cont (M a.1) a.2) u
    exact hG.mono fun _ hx => hx.1
  obtain ⟨R,hs,hR,hr,h⟩ := plateau ho hu f _ h1 h2 Finset.univ
  have hf (i) : flatOn (M i) R := by
    intro x hx
    filter_upwards [hR.mem_nhds hx] with y hy
    simpa only [f,cut_empty] using (h (i,∅) (Finset.mem_univ _) y hy x hx).le
  let g := fun a : A × Finset (Fin d) => fun u => width (sectionSpace (M a.1) R a.2 u)
  have h3 (a u) : g a u ≤ p+q := Nat.add_le_add (limits _).1 (limits _).2
  have h4 (a u) : ∀ᶠ x in 𝓝 u, g a u ≤ g a x := sec_lower hR (hf a.1) u
  obtain ⟨W,hw,ho',hn,he⟩ := plateau hR hr g _ h3 h4 Finset.univ
  obtain ⟨V,hv,hV,hvn,hb⟩ := subbox ho' hn
  exact ⟨R,V,hs,hvn,hV,hv.trans hw,fun i => ⟨hv.trans hw,hR,hV,hb,
    fun S => h (i,S) (Finset.mem_univ _),
    fun S u hu v hv' => he (i,S) (Finset.mem_univ _) _ (hv hu) _ (hv hv')⟩⟩

end Geometry

end MatrixComplexity.LimitedRandomness
