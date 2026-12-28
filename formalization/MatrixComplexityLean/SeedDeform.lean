import MatrixComplexityLean.SeedField

/-! # Lowering a compact sublevel when no critical point lies on its upper face -/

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


theorem flow_inside (hR : 0 < R) (b : ℝ)
    (hf : ∀ z ∈ disk I R, AnalyticAt ℝ f z) :
    ∀ᶠ t in puncture, MapsTo (flow R b t f) (disk I R) (disk I R) := by
  suffices he : ∀ᶠ t in puncture, ∀ z ∈ disk I R, z ∈ disk I R → flow R b t f z ∈ disk I R from
    he.mono fun _ h z hz => h z hz hz
  apply uniform (compact I R)
  intro z hz
  let l := 𝓝 z ×ˢ puncture
  have hx : Tendsto Prod.fst l (𝓝 z) := tendsto_fst
  have ht : Tendsto Prod.snd l (𝓝 0) :=
    (show Tendsto Prod.snd l puncture from tendsto_snd).mono_right nhdsWithin_le_nhds
  have h1 := (hf z hz).continuousAt.tendsto.comp hx
  have hg := (grad_cont (hf z hz)).tendsto.comp hx
  have hd : Continuous (fun y : (I → ℝ) × (I → ℝ) => dp y.1 y.2) := by unfold dp; fun_prop
  have he := (hd.tendsto _).comp (hx.prodMk_nhds hg)
  have hs := (((ht.const_mul (-2)).mul ((h1.sub_const b).pow 2)).mul he).eventually
    (gt_mem_nhds (show -2 * 0 * (f z - b)^2 * dp z (grad f z) < 1 by simp))
  filter_upwards [hs] with p hp hy
  exact inside hR hy (le_of_lt hp)

theorem flow_lower (hR : 0 < R) (hb : b < c)
    (hf : ∀ z ∈ disk I R, AnalyticAt ℝ f z)
    (hn : ∀ z ∈ disk I R, f z = c → ¬ crit R z (grad f z)) :
    ∀ᶠ t in puncture, ∀ z ∈ disk I R, f z ≤ c → f (flow R b t f z) < c := by
  apply uniform (compact I R)
  intro z hz
  let l := 𝓝 z ×ˢ puncture
  have hx : Tendsto Prod.fst l (𝓝 z) := tendsto_fst
  have ht : Tendsto Prod.snd l puncture := tendsto_snd
  have h0 := ht.mono_right nhdsWithin_le_nhds
  have hg := hf z hz
  have hf' := hg.continuousAt.tendsto.comp hx
  obtain ⟨a,ha,e⟩ := flow_tangent hR b hg
  rcases lt_trichotomy (f z) c with h|h|h
  · have hu : Tendsto (fun y => flow R b y.2 f y.1) l (𝓝 z) := by
      simp_rw [e]
      simpa using hx.add (h0.smul ha)
    exact ((hg.continuousAt.tendsto.comp hu).eventually (gt_mem_nhds h)).mono
      fun _ he _ => he
  · have hd : fderiv ℝ f z (speed R (f z - b) z (grad f z)) < 0 := by
      rw [← grad_pair,speed,dp_scalar]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (by linarith)) (face hR hz (hn z hz h))
    filter_upwards [step_down hg.hasStrictFDerivAt hx ha ht hd] with y hy hy'
    rw [e]
    exact hy.trans_le hy'
  · exact (hf'.eventually (lt_mem_nhds h)).mono fun _ he hl =>
      False.elim (not_lt_of_ge hl he)

end Link

end MatrixComplexity.LimitedRandomness
