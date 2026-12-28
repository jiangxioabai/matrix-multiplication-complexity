import MatrixComplexityLean.PrecisionUniform

/-! # Limit on a subball, continuation and the dimension-by-dimension border bound -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


open Hessian Oscillation
namespace Mixed


open RidgePrediction
variable {D : Set (Space m h)} {π : Pattern m h}

theorem captured {x : Space m h} (hx : x ∈ interior D)
    (ht : ∃ᶠ ε in 𝓝[>] (0:ℝ), tracks D s ε π) :
    InZariskiClosure (Hessian.image π.2 (6*π.1)) (target x) := by
  intro P hp
  by_contra he
  have hc : ContinuousAt (target (m:=m) (h:=h)) x := continuousAt_pi.mpr fun i =>
    (Complex.ofRealCLM.continuous.continuousAt.comp
      (analytic_mixed i.1.1 i.2.1.succ i.1.2.succ i.2.2.succ x).continuousAt)
  have hne : ∀ᶠ z in 𝓝 (target x), MvPolynomial.eval z P ≠ 0 :=
    P.continuous_eval.continuousAt.eventually_ne he
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp hne
  have hn : D ∩ target ⁻¹' Metric.ball (target x) (δ/2) ∈ 𝓝 x :=
    inter_mem (mem_interior_iff_mem_nhds.mp hx) (hc (Metric.ball_mem_nhds _ (by positivity)))
  obtain ⟨ρ,hρ,hU⟩ := Metric.mem_nhds_iff.mp hn
  let η := ρ / ((samples m h s:ℝ)+2)
  have hη : 0 < η := by unfold η; positivity
  have hs : spanSize m h s η = ρ := mul_div_cancel₀ ρ (by positivity : (samples m h s:ℝ)+2 ≠ 0)
  have hv : Metric.ball x (spanSize m h s η) ⊆ D ∩ target ⁻¹' Metric.ball (target x) (δ/2) := by
    rwa [hs]
  let g := fun a : ℝ => 16*(((m:ℝ)+1)*a)/η^2
  have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), g ε < δ/2 := by
    have ht' : Continuous g := by unfold g; fun_prop
    exact (ht'.continuousAt.continuousWithinAt.tendsto).eventually
      (gt_mem_nhds (by simpa [g] using hδ : g 0 < δ/2))
  obtain ⟨ε,he',he''⟩ := (ht.and_eventually hsmall).exists
  obtain ⟨y,hy,z,hz,hnear⟩ := he' x η hη (fun y hy => (hv hy).1)
  have hzy : dist (target y) z < δ/2 := (dist_pi_lt_iff (by positivity)).mpr fun i => by
    rw [dist_eq_norm]
    exact (hnear i).trans_lt he''
  have hyx : dist (target y) (target x) < δ/2 := (hv hy).2
  have hzb : z ∈ Metric.ball (target x) δ := by
    rw [Metric.mem_ball]
    linarith [dist_triangle (target x) (target y) z,dist_comm z (target x),
      dist_comm (target x) (target y)]
  exact hB hzb (hp z hz)

theorem lower (ar : Arcs) (kh : Khovanskii)
    (hz : Heintz) (hu : (interior D).Nonempty)
    (ha : ∀ ε : ℝ, 0 < ε → Approximates D ε s) :
    bound (m+1) m h ≤ 12*(s+m) := by
  obtain ⟨π,hπ,htr⟩ := common kh ha
  have hall := extended hu (π:=π) fun _ hx => captured hx htr
  obtain ⟨hk,l,G,hG,hf⟩ := hπ
  apply (bound_le (border_of_image hG ar ?_)).trans (Nat.mul_le_mul_left 12 hk)
  rw [hf]
  by_contra hn
  let M := 128 + (m+1) + (m+1)*m + Fintype.card (Zone m h) + (8*π.1+1)
  have he : ∀ i, (π.2 i).wt ≤ M := by
    rw [← hf]
    intro i
    exact (hG.small.out i).2.trans (by unfold M; omega)
  obtain ⟨u,w,_,_,hbad,_⟩ := separation hz (M:=M) (by unfold M; omega) (by unfold M; omega)
    (by unfold M; omega) (by unfold M; omega) (by unfold M Zone; omega) he hn
  apply hbad
  have hx := hall (anchor h u w)
  have he' : target (anchor h u w) = fun i : Zone m h => ((embed (marker u w) i:ℝ):ℂ) :=
    funext fun i => congrArg Complex.ofReal (anchor_block u w i)
  rwa [he'] at hx

end Mixed

open Hessian RidgePrediction

theorem theorem_4_1 (ar : Arcs) (kh : Khovanskii)
    (hz : Heintz) (hn : 2 ≤ n) (hd : 2 ≤ d)
    (D : Set (Data (Inputs n d))) (hu : (interior D).Nonempty) :
    bound n (n-1) (d-1) ≤ 14*(border D+n-1) := by
  cases n with
  | zero => omega
  | succ m =>
    cases d with
    | zero => omega
    | succ h =>
      have hh := Mixed.lower ar kh hz hu (border_spec D)
      simp only [Nat.add_sub_cancel]
      omega

end MatrixComplexity.AttentionPrecision
