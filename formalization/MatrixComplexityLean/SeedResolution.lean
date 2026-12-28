import MatrixComplexityLean.SeedTerms

/-! # Matching orders at the central conormal -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Geometry.Double

variable [Fintype I] {c l : I → ℝ} {a b t z : ℝ}

variable {W : Type} [AddCommGroup W] [Module ℝ W]

theorem match_frac {r s : ℝ}
    (h : ∀ᶠ t in 𝓝[≠] (0:ℝ), r + t*s + t^2*fractions l c t =
      t^2*((x+t*y)/(1+t*a+t^2*b))) :
    resolved a b x y l := by
  let g := fun t : ℝ => (x+t*y)/(1+t*a+t^2*b)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hg : Tendsto g (𝓝[≠] (0:ℝ)) (𝓝 x) := by
    have hc : ContinuousAt g 0 := by unfold g; fun_prop (disch:=simp)
    simpa [g] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have hn := tendsto_nhds_unique_of_eventuallyEq
    (((tendsto_const_nhds (x:=r)).add (ht.mul (tendsto_const_nhds (x:=s)))).add
      ((ht.pow 2).mul (frac_limit l c))) ((ht.pow 2).mul hg) h
  have hr : r = 0 := by simpa using hn
  have h1 : ∀ᶠ t in 𝓝[≠] (0:ℝ), s+t*fractions l c t = t*g t := by
    filter_upwards [h,self_mem_nhdsWithin] with t he ht
    rw [hr] at he
    apply mul_left_cancel₀ (show t ≠ 0 from ht)
    unfold g
    linear_combination he
  have hs : s = 0 := by
    simpa using tendsto_nhds_unique_of_eventuallyEq
      ((tendsto_const_nhds (x:=s)).add (ht.mul (frac_limit l c))) (ht.mul hg) h1
  refine ⟨c,?_⟩
  have hd : ∀ᶠ t in 𝓝[≠] (0:ℝ), 1+t*a+t^2*b ≠ 0 :=
    (show Continuous (fun t : ℝ => 1+t*a+t^2*b) by fun_prop).continuousAt.continuousWithinAt
      |>.eventually_ne (by simp)
  filter_upwards [h1,self_mem_nhdsWithin,hd] with t he ht hd
  rw [hs,zero_add] at he
  rw [mul_left_cancel₀ (show t≠0 from ht) he]
  exact mul_div_cancel₀ _ hd

theorem Simple.detect (S : Simple W I) (v w : W) (hn : ∀ i, S.h i v ≠ 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), S.value (v+t • w) = t^2*((x+t*y)/(1+t*a+t^2*b))) :
    resolved a b x y (fun i => S.slopes v i w) := by
  obtain ⟨c,r,s,hc⟩ := S.expansion v w hn
  apply match_frac (c:=c) (r:=r) (s:=s)
  filter_upwards [hc,he.filter_mono nhdsWithin_le_nhds] with t h1 h2
  exact h1.symm.trans h2

end Geometry.Double

end MatrixComplexity.LimitedRandomness
