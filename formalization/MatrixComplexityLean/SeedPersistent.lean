import MatrixComplexityLean.SeedFoot

/-! # Stable spans of the fibers over open subsets -/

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
variable {V : Set (XY p d q → ℝ)}


theorem total_le (h : ∀ v ∈ V, normals L v ≤ W) : total L V ≤ W :=
  iSup_le fun v => h _ v.property

theorem total_mono (h : U ⊆ V) : total L U ≤ total L V :=
  total_le fun _ hv => normal_total (h hv)

structure Stable (L : MapV ℝ (XYZ p d q) I) (U : Set (XY p d q → ℝ)) : Prop where
  openSet : IsOpen U
  flat : flatOn L U
  persistent : ∀ V ⊆ U, IsOpen V → V.Nonempty → total L V = total L U

theorem Stable.small (h : Stable L U) (hs : V ⊆ U) (ho : IsOpen V) : Stable L V where
  openSet := ho
  flat v hv := h.flat _ (hs hv)
  persistent A ha hop hn :=
    (h.persistent A (ha.trans hs) hop hn).trans (h.persistent V hs ho (hn.mono ha)).symm

theorem stable_box (L : MapV ℝ (XYZ p d q) I) (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ V, V ⊆ U ∧ V.Nonempty ∧ Stable L V := by
  have hb (x) : linearSize (pull L x) ≤ size (XY p d q) := by
    simpa [size] using (LinearMap.range (pull L x)).finrank_le
  have he (x) : ∀ᶠ y in 𝓝 x, linearSize (pull L x) ≤ linearSize (pull L y) := by
    obtain ⟨_,hh⟩ := chart (pull_cont L) x
    exact hh.mono fun _ h => h.1
  obtain ⟨R,hs,hop,hn,h⟩ := plateau ho hu (fun _ : Unit => fun x => linearSize (pull L x))
    _ (fun _ => hb) (fun _ => he) Finset.univ
  have hf : flatOn L R := by
    intro x hx
    filter_upwards [hop.mem_nhds hx] with y hy
    exact (h () (Finset.mem_univ _) y hy x hx).le
  have hh : ∃ n : ℕ, ∃ V ⊆ R, IsOpen V ∧ V.Nonempty ∧ widthOf (total L V) = n :=
    ⟨_,R,Subset.rfl,hop,hn,rfl⟩
  obtain ⟨V,hv,h1,h2,h3⟩ := Nat.find_spec hh
  refine ⟨V,hv.trans hs,h2,h1,fun x hx => hf x (hv hx),?_⟩
  intro W hw hw' hw''
  apply Submodule.eq_of_le_of_finrank_le (total_mono hw)
  exact h3.le.trans (Nat.find_min' hh ⟨W,hw.trans hv,hw',hw'',rfl⟩)

theorem deform_normal (h : Stable L U) (hu : u ∈ U) {M : Zed p q → ℝ}
    (hm : M ∈ normals L u) :
    ∃ f, Tendsto f (𝓝 u) (𝓝 M) ∧ ∀ᶠ x in 𝓝 u, f x ∈ normals L x := by
  obtain ⟨a,ha,rfl⟩ := hm
  obtain ⟨f,hf,hk⟩ := section_ker (pull_cont L) (h.flat u hu) ha
  exact ⟨_,((adj (window L)).continuous_of_finiteDimensional.tendsto a).comp hf,
    hk.mono fun _ he => ⟨_,he,rfl⟩⟩

end Geometry

end MatrixComplexity.LimitedRandomness
