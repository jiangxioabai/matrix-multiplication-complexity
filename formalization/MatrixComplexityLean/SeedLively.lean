import MatrixComplexityLean.SeedProbes

/-! # Finding a single visible direction on a neighborhood -/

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

open Straight
local notation "ι" => RingHom.id ℝ
variable {T : Type} [Fintype T] {S : Straight ℝ (XYZ p d q) T m}
    {u : XY p d q → ℝ} {L : Lens ℝ K} {a : K}
open Arcs
variable {e : ℝ → Zed p q → ℝ} {v : Zed p q → K}
variable {U V : Set (XY p d q → ℝ)} {W : SpaceV (Zed p q)}

theorem analytic_pair (z : (XY p d q → ℝ) × (Zed p q → ℝ)) :
    AnalyticAt ℝ (fun a : (XY p d q → ℝ) × (Zed p q → ℝ) => translate a.1 a.2) z := by
  have hp (i : XY p d q) : AnalyticAt ℝ
      (fun a : (XY p d q → ℝ) × (Zed p q → ℝ) => a.1 i) z :=
    (analytic_proj i z.1).fun_comp (f:=Prod.fst) (x:=z) analyticAt_fst
  apply analyticAt_pi_iff.mpr
  rintro (i|i)
  · exact hp i
  · exact (Finset.analyticAt_fun_sum _ fun k _ =>
      (hp (.inl (i.1,k))).fun_mul (hp (.inr (k,i.2)))).fun_add
      ((analytic_proj i z.2).fun_comp (f:=Prod.snd) (x:=z) analyticAt_snd)

theorem from_line (y : Zed p q → ℝ) (i : T)
    (h : ∀ t ∈ Icc (0:ℝ) 1, S.valid ι realOps (translate u (t • y)))
    (hy : probes S u i y ≠ 0) : Live (probes S u) y := by
  have ha : AnalyticOnNhd ℝ (fun t : ℝ => probes S u i (t • y)) (Icc 0 1) :=
    fun t ht => (analytic_test S u (h t ht) i).fun_comp
      (f:=fun s : ℝ => s • y) (x:=t) (analyticAt_id.fun_smul analyticAt_const)
  refine ⟨i,fun he => hy ?_⟩
  have hh : AnalyticOnNhd ℝ (fun _ : ℝ => (0:ℝ)) (Icc 0 1) := fun _ _ => analyticAt_const
  simpa using ha.eqOn_of_preconnected_of_eventuallyEq hh isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) he (right_mem_Icc.mpr zero_le_one)


theorem live_near (h : holds S u) (hn : ¬invisible S u W) :
    ∃ y ∈ perp W, ∀ᶠ x in 𝓝 u, Live (probes S x) y := by
  have hv : ∀ᶠ a in 𝓝 (u,(0 : Zed p q → ℝ)), S.valid ι realOps (translate a.1 a.2) :=
    (analytic_pair (u,0)).continuousAt.eventually
      (valid.eventually (by simpa only [at_graph] using h.1) real_smooth)
  obtain ⟨D,hd,E,he,hh⟩ := mem_nhds_prod_iff.mp hv
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp he
  have hy : ∃ y ∈ Metric.ball (0 : Zed p q → ℝ) r, y ∈ perp W ∧
      S.res ι realOps (translate u y) ≠ 0 := by
    by_contra! no
    exact hn ((eventually_mem_set.mpr (Metric.ball_mem_nhds _ hr)).mono no)
  obtain ⟨y,hy,hp,hf⟩ := hy
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hf
  have h0 : S.valid ι realOps (translate u y) := hh (mk_mem_prod (mem_of_mem_nhds hd) (hs hy))
  have ht : ContinuousAt (fun x => probes S x j y) u :=
    (h0.res real_smooth j).continuousAt.comp (f:=fun x => translate x y)
      ((analytic_pair (u,y)).continuousAt.comp (f:=fun x => (x,y)) (by fun_prop))
  refine ⟨y,hp,?_⟩
  filter_upwards [hd,ht.eventually_ne (show probes S u j y ≠ 0 from hj)] with x hx he
  refine from_line y j (fun t h => hh (mk_mem_prod hx (hs ?_))) he
  have hcv := convex_ball (0 : Zed p q → ℝ) r
  simpa using hcv (Metric.mem_ball_self hr) hy (sub_nonneg.mpr h.2) h.1 (sub_add_cancel 1 t)

end Singular

end MatrixComplexity.LimitedRandomness
