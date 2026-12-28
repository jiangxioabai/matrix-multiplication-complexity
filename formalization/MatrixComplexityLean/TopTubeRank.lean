import MatrixComplexityLean.TopTubeRelation
import MatrixComplexityLean.TopBarrierCode
import MatrixComplexityLean.TopDenseChoice

/-! # Charging the mixed derivatives of a selected local minimum -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open scoped ContDiff
variable [DecidableEq I] [DecidableEq J]

theorem barrier_point (T : Tensor I J L) (w : X → Wire (Triple I J L)) (speed : Data X)
    (P : ArithmeticPath X) (t : ℝ) (a : Data X)
    (sel : Data I → Data J → Data L → ℝ → Data L)
    (x : Data I) (y : Data J) (v : Data L)
    (hs : ∀ᶠ p in 𝓝 (x,y,v),
      ContDiffAt ℝ ((1 : ℕ∞ω)+1) (fun z : BlockSpace I J L => sel z.1 z.2.1 z.2.2 t) p)
    (hm : ∀ᶠ p in 𝓝 (x,y,v),
      tubeRel T w speed P (pack (attach a p) t) (sel p.1 p.2.1 p.2.2 t)) :
    CoefficientRankAtMost (mixedError sel x y v t) (12 * P.work) := by
  classical
  obtain ⟨n,Q,tests,hc,hq⟩ := compile_barrier P w (offset speed t a)
  let H := fun z : Data I × Data J => sel z.1 z.2 v t
  let G := fun q : Data (Triple I J L) => fun k => Q.equalityGradient tests q (.inr k)
  let e := (inputEmbed (L := L)).comp (joinInputs (I := I) (J := J))
  let base := e (x,y) + claimEmbed (H (x,y))
  have he (p : Data I × Data J) (z : Data L) :
      e p + claimEmbed z = Sum.elim (Sum.elim p.1 p.2) z := by
    change ArithmeticPath.inputWithClaim (joinInputs p,z) = _
    rw [inputWithClaim_elim,joinInputs_apply]
  have hstat : ∀ᶠ p in 𝓝 (x,y,v),
      let z := sel p.1 p.2.1 p.2.2 t
      Q.StandardRegularAt (e (p.1,p.2.1) + claimEmbed z) ∧
      G (e (p.1,p.2.1) + claimEmbed z) = (1:ℝ) • p.2.2 := by
    filter_upwards [hm] with ⟨x',y',v'⟩ h
    let z := sel x' y' v' t
    let u := Sum.elim x' y'
    have hr : Q.StandardRegularAt (e (x',y') + claimEmbed z) := by
      rw [he]
      exact (hq _).1 h.2.1
    refine ⟨hr,?_⟩
    have hp (z' : Data L) :
        Q.equalityPotential tests (e (x',y') + claimEmbed z') -
            (1:ℝ) * ReverseChain.dot v' z' =
          barrier P (shifted w speed u t a z') - ReverseChain.dot v' z' := by
      rw [he,one_mul,(hq _).2]
      rfl
    obtain ⟨r,hr',hb⟩ := Metric.mem_nhds_iff.mp h.2.2
    apply claimGradient_eq_smul_of_tilted_minimum Q tests (joinInputs (x',y')) v' 1
      (K := Metric.ball z r) (z := z) (mem_interior_iff_mem_nhds.mpr (Metric.ball_mem_nhds z hr')) hr
    intro z' hz
    exact (hp z).le.trans ((show barrier P (shifted w speed u t a z) - ReverseChain.dot v' z ≤
      barrier P (shifted w speed u t a z') - ReverseChain.dot v' z' from hb hz).trans (hp z').ge)
  have hlocal : Tendsto (fun q : Data I × Data J => (q.1,q.2,v)) (𝓝 (x,y)) (𝓝 (x,y,v)) :=
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt
  have hv : Tendsto (fun q : Data L => (x,y,q)) (𝓝 v) (𝓝 (x,y,v)) :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
  have hslice : ∀ᶠ p in 𝓝 (x,y), ContDiffAt ℝ ((1 : ℕ∞ω)+1) H p := by
    have hcd : ContDiff ℝ ((1 : ℕ∞ω)+1) (fun p : Data I × Data J => (p.1,p.2,v)) :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    filter_upwards [hlocal.eventually hs] with p hp
    exact hp.comp p hcd.contDiffAt
  have hdiff : DifferentiableAt ℝ (fun w => sel x y w t) v := by
    have hj : ContDiff ℝ (1 : ℕ∞ω) (fun w : Data L => (x,y,w)) :=
      contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
    exact (((hs.self_of_nhds).of_le (by simp)).comp v hj.contDiffAt).differentiableAt_one
  have hreg : Q.StandardRegularAt base := hstat.self_of_nhds.1
  have hG : HasFDerivAt G (fderiv ℝ G base) base :=
    ((Q.contDiffAt_equalityGradient_outputs (order := 1) tests (Sum.inr : L → Triple I J L) base
      hreg).differentiableAt_one).hasFDerivAt
  have hblock := outputBlock_bijective_of_tilt_family G claimEmbed (e (x,y))
    (fun w => sel x y w t) v hG hdiff.hasFDerivAt one_ne_zero
    ((hv.eventually hstat).mono (fun _ hi => hi.2))
  let left (i : I) : Data I × Data J := (Pi.single i 1,0)
  let right (j : J) : Data I × Data J := (0,Pi.single j 1)
  have hH := coefficientRankAtMost_smooth_selection_hessian Q tests Sum.inr e claimEmbed
    H (x,y) left right ((1:ℝ) • v) hslice hreg
    ((hlocal.eventually hstat).mono fun _ hi => hi.2) hblock
  have heq : mixedError sel x y v t =
      (fun j : I × (J × L) => (fderiv ℝ (fderiv ℝ H) (x,y))
        (right j.2.1) (left j.1) j.2.2) := by
    funext j
    exact mixedError_eq_coordinate_hessian sel x y v t j.1 j.2.1 j.2.2 hslice
  rw [heq]
  obtain ⟨ι,S,d,b,c,hcard,hval⟩ := hH
  exact ⟨ι,S,d,b,c,by omega,hval⟩

end MatrixComplexity.BatchedTop1
