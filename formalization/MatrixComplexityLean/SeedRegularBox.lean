import MatrixComplexityLean.SeedRankTwo
import MatrixComplexityLean.SeedArcRank

/-! # A common open set for every possible selection of active gates -/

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

variable {L : MapV ℝ (XYZ p d q) I} {U V : Set (XY p d q → ℝ)} {u : XY p d q → ℝ}

structure Regular (L : MapV ℝ (XYZ p d q) I) (U : Set (XY p d q → ℝ)) : Prop where
  stable : Stable L U
  equal : ∀ x ∈ U, ∀ y ∈ U, linearSize (pull L x)=linearSize (pull L y)
  kind : oneOn L U ∨ ∀ x ∈ U, ∃ M ∈ normals L x, ¬rankOne M

theorem Regular.small (h : Regular L U) (hs : V ⊆ U) (ho : IsOpen V) : Regular L V :=
  ⟨h.stable.small hs ho,fun x hx y hy => h.equal x (hs hx) y (hs hy),
    h.kind.imp (fun e x hx => e x (hs hx)) (fun e x hx => e x (hs hx))⟩

theorem large_minor (h : Stable L U) (hu : u ∈ U)
    {M} (hm : M ∈ normals L u) (hn : ¬rankOne M) :
    ∀ᶠ x in 𝓝 u, ∃ N ∈ normals L x, ¬rankOne N := by
  obtain ⟨f,hf,he⟩ := deform_normal h hu hm
  unfold rankOne at hn
  push Not at hn
  obtain ⟨i,a,j,b,hg⟩ := hn
  have hh : ∀ᶠ N in 𝓝 M, N (i,j)*N (a,b)-N (i,b)*N (a,j) ≠ 0 :=
    (show Continuous (fun N : Zed p q → ℝ => N (i,j)*N (a,b)-N (i,b)*N (a,j)) by
      fun_prop).continuousAt.eventually_ne (sub_ne_zero.mpr hg)
  filter_upwards [he,hf.eventually hh] with x hx hg
  exact ⟨_,hx,fun hz => hg (sub_eq_zero.mpr (hz i a j b))⟩

theorem refine_one (L : MapV ℝ (XYZ p d q) I) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ V, V ⊆ U ∧ IsOpen V ∧ V.Nonempty ∧ Regular L V := by
  obtain ⟨R,hr,hnr,hs⟩ := stable_box L ho hn
  have hb (x) : linearSize (pull L x) ≤ size (XY p d q) := by
    simpa [size] using (LinearMap.range (pull L x)).finrank_le
  have he (x) : ∀ᶠ y in 𝓝 x, linearSize (pull L x) ≤ linearSize (pull L y) := by
    obtain ⟨_,hh⟩ := Geometry.chart (pull_cont L) x
    exact hh.mono fun _ h => h.1
  obtain ⟨D,hd,hop,hh,ha⟩ := plateau hs.openSet hnr (fun _ : Unit => fun x => linearSize (pull L x))
    _ (fun _ => hb) (fun _ => he) Finset.univ
  have hq := ha () (Finset.mem_univ _)
  by_cases hu : oneOn L D
  · exact ⟨D,hd.trans hr,hop,hh,hs.small hd hop,hq,Or.inl hu⟩
  unfold oneOn at hu
  push Not at hu
  obtain ⟨x,hx,M,hm,hn⟩ := hu
  obtain ⟨V,hv,hvo,hvx⟩ := mem_nhds_iff.mp
    ((large_minor hs (hd hx) hm hn).and (show ∀ᶠ y in 𝓝 x, y ∈ D from hop.mem_nhds hx))
  have he : V ⊆ D := fun _ hy => (hv hy).2
  exact ⟨V,(he.trans hd).trans hr,hvo,⟨x,hvx⟩,hs.small (he.trans hd) hvo,
    fun y hy z hz => hq y (he hy) z (he hz),Or.inr fun _ hy => (hv hy).1⟩

theorem refine_family (R : A → MapV ℝ (XYZ p d q) I) (ho : IsOpen U) (hn : U.Nonempty)
    (s : Finset A) : ∃ V, V ⊆ U ∧ IsOpen V ∧ V.Nonempty ∧ ∀ i ∈ s, Regular (R i) V := by
  induction s using Finset.induction_on with
  | empty => exact ⟨U,Subset.rfl,ho,hn,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨V,hv,hop,hh,he⟩ := ih
    obtain ⟨D,hd,hdo,hdn,hg⟩ := refine_one (R i) hop hh
    refine ⟨D,hd.trans hv,hdo,hdn,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hg
    exact (he _ hj).small hd hdo

end Singular

end MatrixComplexity.LimitedRandomness
