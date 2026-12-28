import MatrixComplexityLean.SeedPersistent

/-! # Extending closed conditions from active normal directions -/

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


theorem local_le {V W : SpaceV I} {v : I → ℝ} (hv : v ∈ V)
    (h : ∀ᶠ x in 𝓝 v, x ∈ V → x ∈ W) : V ≤ W := by
  intro x hx
  obtain ⟨t,ht,he,_⟩ := small_step h x
  have hg := W.sub_mem (he (V.add_mem hv (V.smul_mem _ hx))) (h.self_of_nhds hv)
  rw [add_sub_cancel_left] at hg
  simpa [inv_smul_smul₀ ht] using W.smul_mem t⁻¹ hg

theorem Stable.extend_closed (h : Stable L U) (ha : ¬total L U ≤ W)
    {B : Set ((XY p d q → ℝ) × (Zed p q → ℝ))} (hc : IsClosed B)
    (he : ∀ x ∈ U, ∀ N ∈ normals L x, N ∉ W → (x,N) ∈ B)
    (hu : u ∈ U) {M} (hm : M ∈ normals L u) : (u,M) ∈ B := by
  by_contra hn
  obtain ⟨V,hv,D,hd,hs⟩ := mem_nhds_prod_iff.mp (hc.isOpen_compl.mem_nhds hn)
  obtain ⟨f,hf,hk⟩ := deform_normal h hu hm
  have hp : ∀ᶠ x in 𝓝 u, x ∈ U ∧ normals L x ≤ W := by
    filter_upwards [h.openSet.mem_nhds hu,hv,hk,hf.eventually
      (eventually_eventually_nhds.mpr (show ∀ᶠ y in 𝓝 M, y ∈ D from hd))] with x hx hx' hk hd
    refine ⟨hx,local_le hk ?_⟩
    filter_upwards [hd] with y hy hy'
    exact Classical.byContradiction fun h0 => hs (show (x,y) ∈ V ×ˢ D from ⟨hx',hy⟩) (he x hx y hy' h0)
  obtain ⟨Z,hz,ho,hz'⟩ := mem_nhds_iff.mp hp
  apply ha
  rw [← h.persistent Z (fun _ hz' => (hz hz').1) ho ⟨u,hz'⟩]
  exact total_le fun x hx => (hz hx).2

theorem Stable.limit_closed (h : Stable L U) (ha : ¬total L U ≤ W)
    {B : Set ((XY p d q → ℝ) × (Zed p q → ℝ))} (hc : IsClosed B)
    (he : ∀ x t, t ≠ (0:ℝ) → u+t • x ∈ U → ∀ N ∈ normals L (u+t • x), N ∉ W → (x,N) ∈ B)
    (hu : u ∈ U) {M} (hm : M ∈ normals L u) (x : XY p d q → ℝ) : (x,M) ∈ B := by
  obtain ⟨f,hf,hk⟩ := deform_normal h hu hm
  let g := fun t : ℝ => u+t • x
  have ht : Tendsto g (𝓝[≠] 0) (𝓝 u) := by
    simpa [g] using ((show Continuous g by unfold g; fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:={0}ᶜ))
  refine hc.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds (hf.comp ht)) ?_
  filter_upwards [ht.eventually hk,ht.eventually (h.openSet.mem_nhds hu),self_mem_nhdsWithin]
    with t hf' hg ht'
  let P := fun z : (XY p d q → ℝ) × (Zed p q → ℝ) => (t⁻¹ • (z.1-u),z.2)
  have h0 : t ≠ 0 := ht'
  have h1 : P (g t,f (g t)) ∈ B := by
    refine h.extend_closed ha (hc.preimage (show Continuous P by unfold P; fun_prop))
      ?_ hg hf'
    intro y hy N hn ha'
    let v := t⁻¹ • (y-u)
    have hv : u+t • v = y := by unfold v; rw [smul_inv_smul₀ h0]; abel
    exact he v t h0 (by rwa [hv]) N (by rwa [hv]) ha'
  simpa [P,g,inv_smul_smul₀ h0] using h1

end Geometry

end MatrixComplexity.LimitedRandomness
