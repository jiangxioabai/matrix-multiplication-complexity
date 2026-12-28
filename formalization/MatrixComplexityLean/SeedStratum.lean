import MatrixComplexityLean.SeedChart

/-! # Kernel sections over a neighborhood of constant rank -/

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

variable [TopologicalSpace Z] {z : Z} {D : Z → MapV ℝ I J}

theorem chart (hc : ∀ v, Continuous (fun x => D x v)) (z : Z) :
    ∃ G : Z → MapV ℝ J I, ∀ᶠ x in 𝓝 z, linearSize (D z) ≤ linearSize (D x) ∧
      (linearSize (D x) ≤ linearSize (D z) → ∀ y, D x (G x (D x y)) = D x y) ∧
      ∀ y, ContinuousAt (fun r : Z × (J → ℝ) => G r.1 r.2) (x,y) := by
  obtain ⟨B,hB⟩ := genInv (D z)
  let M : Z → MapV ℝ J J := fun x => LinearMap.id + ((D x - D z).comp B)
  have hm (v) : Continuous (fun x => M x v) :=
    continuous_const.add ((hc (B v)).sub continuous_const)
  have he : M z = LinearMap.id := by ext; simp [M]
  refine ⟨fun x => B.comp (invert (M x)),?_⟩
  filter_upwards [inverse_patch hm he] with x hx
  let H := (D x).comp (B.comp (D z))
  have hh (v) : H v = M x (D z v) := by
    simp only [H,M,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.id_apply,hB]
    abel
  have h1 : linearSize (D z) ≤ linearSize H := by
    apply size_ker
    intro a ha
    rw [hh] at ha
    rw [← hx.1 (D z a),ha,map_zero]
  have h2 : LinearMap.range H ≤ LinearMap.range (D x) := LinearMap.range_comp_le_range _ _
  refine ⟨h1.trans (Submodule.finrank_mono h2),?_,fun y =>
    B.continuous_of_finiteDimensional.continuousAt.comp (hx.2 y)⟩
  intro hr y
  have heq := Submodule.eq_of_le_of_finrank_le h2 (hr.trans h1)
  obtain ⟨v,hv⟩ := (show D x y ∈ LinearMap.range H by rw [heq]; exact ⟨_,rfl⟩)
  rw [← hv,LinearMap.comp_apply,hh,hx.1,← hh]
  rfl

theorem section_ker (hc : ∀ v, Continuous (fun x => D x v))
    (hr : ∀ᶠ x in 𝓝 z, linearSize (D x) ≤ linearSize (D z))
    {v : I → ℝ} (hv : D z v = 0) :
    ∃ f : Z → I → ℝ, Tendsto f (𝓝 z) (𝓝 v) ∧ ∀ᶠ x in 𝓝 z, D x (f x) = 0 := by
  obtain ⟨G,hG⟩ := chart hc z
  refine ⟨fun x => v - G x (D x v),?_,?_⟩
  · have ht := (hG.self_of_nhds.2.2 (D z v)).tendsto.comp
      (tendsto_id.prodMk_nhds ((hc v).tendsto z))
    rw [show G (z,D z v).1 (z,D z v).2 = 0 by simp [hv]] at ht
    simpa using (tendsto_const_nhds (x:=v)).sub ht
  filter_upwards [hG,hr] with x hx hu
  rw [map_sub,hx.2.1 hu,sub_self]

end Geometry

end MatrixComplexity.LimitedRandomness
