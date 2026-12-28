import MatrixComplexityLean.SeedRowWidth

/-! # Lower bounds on dimension from continuous sections -/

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

variable [TopologicalSpace Z] {z : Z}

def moving (f : Z → SpaceV I) (z : Z) : SpaceV I where
  carrier := {v | ∃ g : Z → I → ℝ, Tendsto g (𝓝 z) (𝓝 v) ∧ ∀ᶠ x in 𝓝 z, g x ∈ f x}
  zero_mem' := ⟨fun _ => 0,tendsto_const_nhds,Eventually.of_forall fun _ => Submodule.zero_mem _⟩
  add_mem' := by
    rintro a b ⟨g,hg,he⟩ ⟨k,hk,hf⟩
    exact ⟨fun x => g x+k x,hg.add hk,(he.and hf).mono fun x h => (f x).add_mem h.1 h.2⟩
  smul_mem' := by
    rintro c a ⟨g,hg,he⟩
    exact ⟨fun x => c • g x,hg.const_smul c,he.mono fun x h => (f x).smul_mem c h⟩

set_option maxHeartbeats 420000 in
theorem moving_size {f : Z → SpaceV I} (h : f z ≤ moving f z) :
    ∀ᶠ x in 𝓝 z, widthOf (f z) ≤ widthOf (f x) := by
  let b := Module.finBasis ℝ (f z)
  let a := (f z).subtype ∘ b
  have hi : LinearIndependent ℝ a := b.linearIndependent.map' (f z).subtype (f z).ker_subtype
  have he (i) : ∃ g : Z → I → ℝ, Tendsto g (𝓝 z) (𝓝 (a i)) ∧
      ∀ᶠ x in 𝓝 z, g x ∈ f x := h (b i).property
  choose g hg hh using he
  have ht : Tendsto (fun x i => g i x) (𝓝 z) (𝓝 a) := tendsto_pi_nhds.mpr hg
  filter_upwards [ht.eventually hi.eventually,eventually_all.mpr hh] with x hx hmem
  have hs : Submodule.span ℝ (Set.range fun i => g i x) ≤ f x :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem)
  have hr := Submodule.finrank_mono hs
  rw [finrank_span_eq_card hx,Fintype.card_fin] at hr
  exact hr

theorem moving_map {f : Z → SpaceV I} {g : Z → SpaceV J}
    (B : MapV ℝ I J) (h : ∀ z, ∀ v ∈ f z, B v ∈ g z) {v : I → ℝ}
    (hv : v ∈ moving f z) : B v ∈ moving g z := by
  obtain ⟨a,ha,he⟩ := hv
  exact ⟨fun x => B (a x),(B.continuous_of_finiteDimensional.tendsto _).comp ha,
    he.mono fun x hx => h x _ hx⟩

theorem moving_width {f : Z → SpaceV (Zed p q)} (h : f z ≤ moving f z) :
    ∀ᶠ x in 𝓝 z, width (f z) ≤ width (f x) := by
  have hc : cols (f z) ≤ moving (fun x => cols (f x)) z :=
    cols_le fun _ hv j => moving_map (f:=f) (g:=fun x => cols (f x)) (col j) (fun _ _ he => col_mem he j) (h hv)
  have hr : rows (f z) ≤ moving (fun x => rows (f x)) z :=
    rows_le fun _ hv i => moving_map (f:=f) (g:=fun x => rows (f x)) (row i) (fun _ _ he => row_mem he i) (h hv)
  exact ((moving_size (f:=fun x => cols (f x)) hc).and (moving_size (f:=fun x => rows (f x)) hr)).mono fun _ he => Nat.add_le_add he.1 he.2

end Geometry

end MatrixComplexity.LimitedRandomness
