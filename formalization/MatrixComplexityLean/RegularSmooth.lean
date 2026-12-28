import MatrixComplexityLean.RegularVariation

/-! # From the coordinate estimates to a dense definable smooth locus -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

variable [DecidableEq X] {f : Vec X → ℝ} {x : Vec X} {U : Set (Vec X)}

def gradient (f : Vec X → ℝ) (x : Vec X) : Vec X →L[ℝ] ℝ :=
  ∑ i, coef f i x • (ContinuousLinearMap.proj i : Vec X →L[ℝ] ℝ)

theorem has_gradient (ho : IsOpen U) (hx : x ∈ U) (h : ∀ z ∈ U, First f z) :
    HasFDerivAt f (gradient f x) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let N := (Fintype.card X:ℝ)
  let ε := c/(N+1)
  have hp : 0 ≤ N := by unfold N; positivity
  have hε : 0 < ε := by unfold ε; positivity
  have hcost : N * ε ≤ c := by
    calc
      _ ≤ (N+1)*ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      _ = c := by unfold ε; field_simp
  have hv : ∀ᶠ z in 𝓝 x, ∀ i, HasPartial f i z ∧ dist (coef f i z) (coef f i x) < ε := by
    apply eventually_all.mpr
    intro i
    filter_upwards [ho.mem_nhds hx, (h x hx i).2 (Metric.ball_mem_nhds _ hε)] with y hy hd
    exact ⟨(h y hy i).1,hd⟩
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hv
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  have hm := several_axes (f:=f) (x:=x) (y:=y) hδ hε hy (fun z hz => hd hz) Finset.univ
  have he : mix x y Finset.univ = y := by funext i; simp [mix]
  rw [he,Finset.card_univ,← mul_assoc] at hm
  have hn := hm.trans (mul_le_mul_of_nonneg_right hcost dist_nonneg)
  simpa only [gradient,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,Pi.sub_apply,dist_eq_norm,Real.norm_eq_abs] using hn

theorem c_one (ho : IsOpen U) (hx : x ∈ U) (h : ∀ z ∈ U, First f z) :
    ContDiffAt ℝ 1 f x := by
  refine contDiffAt_one_iff.mpr ⟨gradient f,U,ho.mem_nhds hx,?_,fun z hz => has_gradient ho hz h⟩
  unfold gradient
  apply continuousOn_finsetSum
  intro i _ z hz
  exact ((h z hz i).2.smul continuousAt_const).continuousWithinAt

theorem c_two (ho : IsOpen U) (hx : x ∈ U) (h : ∀ z ∈ U, Second f z) :
    ContDiffAt ℝ ((1 : ℕ∞ω)+1) f x := by
  apply (contDiffAt_succ_iff_hasFDerivAt (n:=1)).mpr
  refine ⟨gradient f,⟨U,ho.mem_nhds hx,fun z hz => has_gradient ho hz (fun u hu => (h u hu).1)⟩,
    ?_⟩
  unfold gradient
  exact ContDiffAt.sum fun i _ => (c_one ho hx (fun z hz => (h z hz).2 i)).smul_const _

def smoothLocus (g : Vec X → Vec Y) := interior {x | ∀ i, Second (fun z => g z i) x}

theorem smooth_def (F : ExpField L) {g : Vec X → Vec Y} (hg : DefinableMap L univ g) :
    Form L fun x => x ∈ smoothLocus g :=
  inner F (Form.all (fun i => second_def F (hg i)))

theorem smooth_generic (F : ExpField L) (o : OMinimal L) {g : Vec X → Vec Y}
    (hg : DefinableMap L univ g) : Generic fun x => x ∈ smoothLocus g :=
  Generic.inner (Generic.all fun i => second_generic F o (hg i))

theorem smooth_at {g : Vec X → Vec Y} (hx : x ∈ smoothLocus g) :
    ContDiffAt ℝ ((1 : ℕ∞ω)+1) g x := by
  refine contDiffAt_pi.mpr fun i => c_two isOpen_interior hx ?_
  exact fun _ hz => (interior_subset hz : ∀ j, Second (fun z => g z j) _) i

end MatrixComplexity.Tame.Regular
