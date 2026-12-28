import MatrixComplexityLean.SeedChart

/-! # Simultaneous open neighborhoods for finitely many integer invariants -/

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

variable [TopologicalSpace Z] {U : Set Z}

theorem plateau (hU : IsOpen U) (hu : U.Nonempty)
    (f : A → Z → ℕ) (b : ℕ) (hb : ∀ a z, f a z ≤ b)
    (hc : ∀ a z, ∀ᶠ x in 𝓝 z, f a z ≤ f a x) (s : Finset A) :
    ∃ V : Set Z, V ⊆ U ∧ IsOpen V ∧ V.Nonempty ∧ ∀ a ∈ s, ∀ x ∈ V, ∀ y ∈ V, f a x = f a y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨U,Subset.rfl,hU,hu,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨V,hs,ho,⟨u,hu⟩,he⟩ := ih
    have hn : ∃ n : ℕ, ∃ x ∈ V, b - f a x = n := ⟨_,u,hu,rfl⟩
    obtain ⟨x,hx,hf⟩ := Nat.find_spec hn
    have hm (y) (hy : y ∈ V) : f a y ≤ f a x := by
      have := Nat.find_min' hn (m:=b-f a y) ⟨y,hy,rfl⟩
      have := hb a y
      omega
    obtain ⟨W,hw,hoo,hxw⟩ := mem_nhds_iff.mp ((show ∀ᶠ y in 𝓝 x, y ∈ V from
      ho.mem_nhds hx).and (hc a x))
    have ht {y} (hy : y ∈ W) : f a y = f a x :=
      le_antisymm (hm y (hw hy).1) (hw hy).2
    refine ⟨W,fun _ hy => hs (hw hy).1,hoo,⟨x,hxw⟩,?_⟩
    intro i hi y hy z hz
    rcases Finset.mem_insert.mp hi with rfl|h
    · exact (ht hy).trans (ht hz).symm
    exact he i h y (hw hy).1 z (hw hz).1

def Box (U : Set (I → ℝ)) :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ z : I → ℝ, (∀ i, z i = x i ∨ z i = y i) → z ∈ U

theorem subbox {U : Set (I → ℝ)} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ V, V ⊆ U ∧ IsOpen V ∧ V.Nonempty ∧ Box V := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hu)
  refine ⟨Metric.ball u r,h,Metric.isOpen_ball,⟨u,Metric.mem_ball_self hr⟩,?_⟩
  intro x hx y hy z hz
  rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff hr] at hx hy ⊢
  intro i
  rcases hz i with he|he
  · simpa [he] using hx i
  · simpa [he] using hy i

end Geometry

end MatrixComplexity.LimitedRandomness
