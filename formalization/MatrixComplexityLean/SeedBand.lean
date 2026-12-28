import MatrixComplexityLean.SeedDeform

/-! # The deformation inequality on a small band -/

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

namespace Link

variable {R b c t : ℝ} {x y z g : I → ℝ}

variable {f : (I → ℝ) → ℝ}


theorem band (hR : 0 < R) (hb : b < c)
    (hf : ∀ z ∈ disk I R, AnalyticAt ℝ f z)
    (hn : ∀ z ∈ disk I R, f z = c → ¬ crit R z (grad f z)) :
    ∃ (G : (I → ℝ) → I → ℝ) (d : ℝ), c < d ∧ ContinuousOn G (disk I R) ∧
      MapsTo G (disk I R) (disk I R) ∧ (∀ z, f z = b → G z = z) ∧
      ∀ z ∈ disk I R, f z ≤ d → f (G z) < c := by
  obtain ⟨t,ht,he⟩ := ((flow_inside hR b hf).and (flow_lower hR hb hf hn)).exists
  let G := flow R b t f
  have hg (z) (hz : z ∈ disk I R) : ContinuousAt G z := flow_cont hR b t (hf z hz)
  have hs : ∀ᶠ d in 𝓝[>] c, ∀ z ∈ disk I R, f z ≤ d → f (G z) < c := by
    apply uniform (compact I R)
    intro z hz
    let l := 𝓝 z ×ˢ 𝓝[>] c
    have hx : Tendsto Prod.fst l (𝓝 z) := tendsto_fst
    by_cases h : f z ≤ c
    · have hu := ((hf _ (ht hz)).continuousAt.comp (hg z hz)).tendsto.comp hx
      exact (hu.eventually (gt_mem_nhds (he z hz h))).mono fun _ h' _ => h'
    have hd : Tendsto Prod.snd l (𝓝 c) :=
      (show Tendsto Prod.snd l (𝓝[>] c) from tendsto_snd).mono_right nhdsWithin_le_nhds
    have hu := ((hf z hz).continuousAt.tendsto.comp hx).sub hd
    have he' := hu.eventually (lt_mem_nhds (sub_pos.mpr (lt_of_not_ge h)))
    exact he'.mono fun _ h' hle => False.elim (not_lt_of_ge hle (sub_pos.mp h'))
  obtain ⟨d,hd,h₀⟩ := (hs.and self_mem_nhdsWithin).exists
  exact ⟨G,d,h₀,fun z hz => (hg z hz).continuousWithinAt,ht,fun _ e => flow_fixed _ _ _ e,hd⟩

def Levels (R : ℝ) (f : (I → ℝ) → ℝ) (e : (J → ℝ) → I → ℝ) : Set ℝ :=
  {d | ∃ g : (J → ℝ) → I → ℝ, ContinuousOn g (disk J R) ∧ MapsTo g (disk J R) (disk I R) ∧
    EqOn g e (rim J R) ∧ ∀ x ∈ disk J R, f (g x) ≤ d}

theorem minimax (hR : 0 < R) (hf : ∀ z ∈ disk I R, AnalyticAt ℝ f z)
    (e : (J → ℝ) → I → ℝ)
    (hr : ∀ x ∈ rim J R, f (e x) = b)
    (he : (Levels R f e).Nonempty) (hl : BddBelow (Levels R f e))
    (hb : b < sInf (Levels R f e)) :
    ∃ z ∈ disk I R, f z = sInf (Levels R f e) ∧ crit R z (grad f z) := by
  by_contra! hn
  obtain ⟨G,d,hd,hc,hm,hb',hg⟩ := band hR hb hf hn
  obtain ⟨s,⟨g,hg0,hg1,hg2,hg3⟩,hs⟩ := exists_lt_of_csInf_lt he hd
  have home := hm.comp hg1
  have hcont := hc.comp hg0 hg1
  have hcf : ContinuousOn f (disk I R) := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hmx⟩ := (compact J R).exists_isMaxOn ⟨_,center J hR.le⟩ (hcf.comp hcont home)
  apply (hg _ (hg1 hx) ((hg3 _ hx).trans hs.le)).not_ge
  apply csInf_le hl
  refine ⟨G ∘ g,hcont,home,?_,fun _ hy => hmx hy⟩
  intro y hy
  rw [Function.comp_apply,hg2 hy]
  exact hb' _ (hr y hy)

end Link

end MatrixComplexity.LimitedRandomness
