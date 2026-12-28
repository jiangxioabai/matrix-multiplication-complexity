import MatrixComplexityLean.SeedStripSlope

/-! # Extending a weighted arc by one transverse constraint -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Arcs
open Asymptotics
variable [Fintype I] [Fintype J]

variable {N : ℕ} {P : Series} {f g : Plane → ℝ} {F G : ℝ → ℝ}

theorem vertical_live (h : Partial f g) (hf : f 0=0)
    (he : ¬∀ᶠ t in 𝓝 (0:ℝ), f (0,t)=0) : ¬∀ᶠ t in 𝓝 (0:ℝ), g (0,t)=0 := by
  intro hg
  apply he
  have ht : Tendsto (fun t : ℝ => ((0,t):Plane)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun s => f (0,s)) 0 t := by
    filter_upwards [ht.eventually h,hg] with t hv ht
    simpa only [ht] using hv
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp hh
  have hs : IsOpen (Metric.ball (0:ℝ) r) := Metric.isOpen_ball
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t hu
  refine Eq.trans (hs.is_const_of_deriv_eq_zero (f:=fun s => f (0,s))
    (convex_ball (0:ℝ) r).isPreconnected ?_ ?_ hu (Metric.mem_ball_self hr)) hf
  · exact fun s h => (hd h).differentiableAt.differentiableWithinAt
  · exact fun _ h => (hd h).deriv

theorem upgrade (f g : I → Plane → ℝ) (hk : 0 < k) (h : ∀ i, Partial (f i) (g i))
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hf : ∀ i, f i 0=0)
    (hs : ∀ i, BoundedBy k (fun t => f i (t,0)))
    (he : ∃ i, ¬∀ᶠ t in 𝓝 (0:ℝ), f i (0,t)=0) :
    ∃ N a b, k ≤ N ∧ 0 < a ∧ 0 < b ∧ b*k ≤ min a b * N ∧
      ∀ᶠ c : ℕ in atTop, (∀ i, BoundedBy (b*k) (fun t => f i (t^b,(c:ℝ)*t^a))) ∧
        ∃ i, ¬BoundedBy (b*k) (fun t => g i (t^b,(c:ℝ)*t^a)) := by
  obtain ⟨i,hi⟩ := he
  choose P hp using hg
  obtain ⟨n,hn⟩ := vertical_coeff (hp i) (vertical_live (h i) (hf i) hi)
  let N := max k (n+1)
  obtain ⟨a,b,H⟩ := contact P hk (le_max_left k (n+1)) i (le_max_right k (n+1)) hn
  obtain ⟨j,v,hv,hd⟩ := H.attains
  have ha := H.pos
  have hl : a ≤ b*k := by omega
  refine ⟨N,a,b,le_max_left _ _,ha,H.step,H.remainder,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),
    analytic_detect (hp j) ha H.step H.remainder ⟨v,hv,by omega⟩] with c hc he
  refine ⟨fun i => value_bound (by exact_mod_cast hc) ha H.step hl (h i) ?_ (hs i),j,he⟩
  apply analytic_uniform (hp i) ha H.step ((Nat.sub_le _ _).trans H.remainder)
  exact fun l h => Nat.sub_le_iff_le_add.mpr (H.lower i l h)

end Arcs

end MatrixComplexity.LimitedRandomness
