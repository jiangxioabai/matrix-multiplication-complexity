import Mathlib.Topology.Baire.CompleteMetrizable
import MatrixComplexityLean.VerificationSmoothStripLimit
import MatrixComplexityLean.VerificationTiltedMinimizerRank

/-!
# The border-rank conclusion for a strip of regular tilted minima

Stationarity supplies the mixed rank on the strip. The signed-gap argument
then transfers this rank bound to the coefficient limit.
-/

namespace MatrixComplexity.MatrixProductVerification

open AnalyticRank BilinearAlgorithms Filter Set
open scoped ContDiff Topology

variable {A I J L : Type*} [Fintype A] [Fintype I] [Fintype J] [Fintype L]
  [DecidableEq I] [DecidableEq J]

theorem mem_rankClosure_of_regular_tilted_minimizer_strip
    {n : ℕ} (P : Program (A ⊕ L) n) (tests : List (Fin n × Fin n)) (K : Set (L → ℝ))
    (assemble : ((I → ℝ) × (J → ℝ)) →L[ℝ] (A → ℝ))
    (selected : (I → ℝ) → (J → ℝ) → (L → ℝ) → ℝ → L → ℝ)
    (target : I × (J × L) → ℝ) (X : Set (I → ℝ)) (Y : Set (J → ℝ)) (W : Set (L → ℝ))
    (hX : IsOpen X) (hY : IsOpen Y) (hW : IsOpen W) (hne : (X ×ˢ (Y ×ˢ W)).Nonempty)
    (hconv : ∀ x ∈ X, ∀ y ∈ Y, ∀ v ∈ W, ∀ k,
      Tendsto (fun t => selected x y v t k) (𝓝[>] (0 : ℝ)) (𝓝 (bilinearValue target x y k)))
    (hsmooth : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ X, ∀ y ∈ Y, ∀ v ∈ W,
      ContDiffAt ℝ ((1 : ℕ∞ω) + 1)
        (fun w : (I → ℝ) × ((J → ℝ) × (L → ℝ)) => selected w.1 w.2.1 w.2.2 t) (x, y, v))
    (hmin : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ X, ∀ y ∈ Y, ∀ v ∈ W,
      IsRegularTiltedMinimum P tests K (assemble (x, y)) v t (selected x y v t))
    (hstable : let err := fun x y v t k => selected x y v t k - bilinearValue target x y k
      ∀ (p : ↥(X ×ˢ (Y ×ˢ W))) (e : I × (J × L)) (s : Bool) (ε : ℝ),
        (∀ᶠ t in 𝓝[>] (0 : ℝ), ε ≤ signedGapSign s *
          mixedError err p.val.1 p.val.2.1 p.val.2.2 t e) ∨
        ∀ᶠ t in 𝓝[>] (0 : ℝ), signedGapSign s *
          mixedError err p.val.1 p.val.2.1 p.val.2.2 t e < ε) :
    target ∈ closure {M | CoefficientRankAtMost M (6 * P.nonlinearCount)} := by
  classical
  apply mem_rankClosure_of_positive_smooth_strip selected target (6 * P.nonlinearCount)
    X Y W hX hY hW hne hconv hsmooth ?_ hstable
  have hpositive : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [hsmooth, hmin, hpositive] with t hs hm ht
  intro x hx y hy v hv
  let Sel := fun w : (I → ℝ) × (J → ℝ) => selected w.1 w.2 v t
  let G := fun q : (A ⊕ L) → ℝ => fun k => P.equalityGradient tests q (.inr k)
  let embedIn := (inputEmbed (L := L)).comp assemble
  let base := embedIn (x, y) + claimEmbed (Sel (x, y))
  have hlocalXY : ∀ᶠ p in 𝓝 (x, y), p ∈ X ×ˢ Y := (hX.prod hY).mem_nhds ⟨hx, hy⟩
  have hlocalV : ∀ᶠ v' in 𝓝 v, v' ∈ W := hW.mem_nhds hv
  have hslice (p : (I → ℝ) × (J → ℝ)) (hp : p ∈ X ×ˢ Y) :
      ContDiffAt ℝ ((1 : ℕ∞ω) + 1) Sel p := by
    have hembed : ContDiff ℝ ((1 : ℕ∞ω) + 1)
        (fun p : (I → ℝ) × (J → ℝ) => (p.1, p.2, v)) :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    exact (hs p.1 hp.1 p.2 hp.2 v hv).comp p hembed.contDiffAt
  have hstat (p : (I → ℝ) × (J → ℝ)) (hp : p ∈ X ×ˢ Y) (w : L → ℝ) (hw : w ∈ W) :
      G (embedIn p + claimEmbed (selected p.1 p.2 w t)) = t • w := by
    obtain ⟨hi, hr, hmin'⟩ := hm p.1 hp.1 p.2 hp.2 w hw
    exact claimGradient_eq_smul_of_tilted_minimum P tests (assemble p) w t hi hr hmin'
  have hdiff : DifferentiableAt ℝ (fun w => selected x y w t) v := by
    have hembed : ContDiff ℝ (1 : ℕ∞ω) (fun w : L → ℝ => (x, y, w)) :=
      contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
    exact (((hs x hx y hy v hv).of_le (by simp)).comp v hembed.contDiffAt).differentiableAt_one
  have hreg : P.StandardRegularAt base := (hm x hx y hy v hv).2.1
  have hG : HasFDerivAt G (fderiv ℝ G base) base :=
    ((P.contDiffAt_equalityGradient_outputs (order := 1) tests (Sum.inr : L → A ⊕ L) base hreg).differentiableAt_one).hasFDerivAt
  have hblock := outputBlock_bijective_of_tilt_family G claimEmbed (embedIn (x, y))
    (fun w => selected x y w t) v hG hdiff.hasFDerivAt ht.ne'
      (hlocalV.mono (fun w hw => hstat (x, y) ⟨hx, hy⟩ w hw))
  let left (i : I) : (I → ℝ) × (J → ℝ) := (Pi.single i 1, 0)
  let right (j : J) : (I → ℝ) × (J → ℝ) := (0, Pi.single j 1)
  have hH := coefficientRankAtMost_smooth_selection_hessian P tests Sum.inr embedIn claimEmbed
    Sel (x, y) left right (t • v) (hlocalXY.mono hslice) hreg
      (hlocalXY.mono (fun p hp => hstat p hp v hv)) hblock
  have heq : mixedError selected x y v t =
      (fun e : I × (J × L) => (fderiv ℝ (fderiv ℝ Sel) (x, y)) (right e.2.1) (left e.1) e.2.2) := by
    funext e
    exact mixedError_eq_coordinate_hessian selected x y v t e.1 e.2.1 e.2.2 (hlocalXY.mono hslice)
  rw [heq]
  exact hH

end MatrixComplexity.MatrixProductVerification
