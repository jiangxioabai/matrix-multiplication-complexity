import MatrixComplexityLean.SeedCut

/-! # Moving the base point of an isolated square system -/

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

namespace Holomorphic

def LocallyOnto (f : (I → ℂ) → I → ℂ) :=
  ∀ s ∈ 𝓝 (0 : I → ℂ), f '' s ∈ 𝓝 (0 : I → ℂ)

theorem local_surjectivity (ho : LocalOpen)
    {f : (X → ℂ) → (I → ℂ) → I → ℂ} {u : X → ℂ}
    (ha : AnalyticAt ℂ (fun z : (X → ℂ) × (I → ℂ) => f z.1 z.2) (u,0))
    (hf : ∀ᶠ x in 𝓝 u, f x 0 = 0) (hi : single (f u)) :
    ∀ᶠ x in 𝓝 u, LocallyOnto (f x) := by
  let G := fun z : (X → ℂ) × (I → ℂ) => (z.1, f z.1 z.2)
  have he : ∀ᶠ z in 𝓝 (u,0), G z = G (u,0) → z = (u,0) := by
    filter_upwards [continuous_snd.continuousAt.eventually hi] with z hz ha
    have h1 : z.1 = u := congrArg Prod.fst ha
    have h2 : f z.1 z.2 = f u 0 := congrArg Prod.snd ha
    rw [h1,hf.self_of_nhds] at h2
    exact Prod.ext h1 (hz h2)
  have h := ho (f:=G) (analyticAt_fst.prod ha) he
  have ht : Tendsto (fun x : X → ℂ => (x,(0:I → ℂ))) (𝓝 u) (𝓝 (u,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually h,hf] with x hx h0 s hs
  have h1 := hx (Prod.snd ⁻¹' s) (continuous_snd.continuousAt.preimage_mem_nhds hs)
  rw [show G (x,0) = (x,0) from Prod.ext rfl h0] at h1
  have ht' : Tendsto (fun y : I → ℂ => (x,y)) (𝓝 0) (𝓝 (x,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  apply Filter.mem_of_superset (show (fun y => (x,y)) ⁻¹' (G '' (Prod.snd ⁻¹' s)) ∈ 𝓝 (0:I → ℂ) from ht' h1)
  rintro y ⟨⟨x',y'⟩,hy',h'⟩
  have h2 : x' = x := congrArg Prod.fst h'
  subst x'
  exact ⟨y',hy',congrArg Prod.snd h'⟩

theorem LocallyOnto.small {f : (I → ℂ) → I → ℂ} (h : LocallyOnto f)
    (w : I → ℂ) (s : Set (I → ℂ)) (hs : s ∈ 𝓝 0) :
    ∀ᶠ (r : ℝ) in puncture, ∃ x ∈ s, f x = (r:ℂ) • w := by
  have he : Continuous (fun r : ℝ => (r:ℂ) • w) := by fun_prop
  have ht : Tendsto (fun r : ℝ => (r:ℂ) • w) puncture (𝓝 0) := by
    simpa using (he.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  exact ht (h s hs)

end Holomorphic

end MatrixComplexity.LimitedRandomness
