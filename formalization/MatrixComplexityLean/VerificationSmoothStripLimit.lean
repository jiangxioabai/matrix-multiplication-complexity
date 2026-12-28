import MatrixComplexityLean.VerificationSignedRectangle
import MatrixComplexityLean.VerificationSignStabilization
import MatrixComplexityLean.VerificationSmoothRectangles
import MatrixComplexityLean.VerificationTiltedRank

/-!
# Border rank from a smooth positive-tilt strip

The mixed derivative argument uses continuity and smoothness only on a
positive-side tail of the tilt parameter. Stabilization of each signed
coefficient gap suffices in the one-dimensional tilt fibers.
-/

namespace MatrixComplexity.MatrixProductVerification

open BilinearAlgorithms Filter Set
open scoped ContDiff Topology

variable {I J L V : Type*} [Fintype I] [Fintype J] [Fintype L]
  [DecidableEq I] [DecidableEq J] [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [DecidableEq I] [DecidableEq J] [Fintype L] in
private theorem contDiff_bilinearValue_at_output (target : I × (J × L) → ℝ) (k : L) :
    ContDiff ℝ ((1 : ℕ∞ω) + 1)
      (fun w : (I → ℝ) × (J → ℝ) => bilinearValue target w.1 w.2 k) := by
  unfold bilinearValue
  refine ContDiff.sum (fun i _ => ContDiff.sum (fun j _ => ?_))
  have hi : ContDiff ℝ ((1 : ℕ∞ω) + 1) (fun w : (I → ℝ) × (J → ℝ) => w.1 i) :=
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have hj : ContDiff ℝ ((1 : ℕ∞ω) + 1) (fun w : (I → ℝ) × (J → ℝ) => w.2 j) :=
    (contDiff_apply ℝ ℝ j).comp contDiff_snd
  exact (contDiff_const.mul hi).mul hj

private theorem signed_gap_eventually {D : Type*} [Finite D] (gap : D → ℝ → ℝ) (ε : ℝ)
    (hstable : ∀ d, (∀ᶠ t in 𝓝[>] (0 : ℝ), ε ≤ gap d t) ∨
      ∀ᶠ t in 𝓝[>] (0 : ℝ), gap d t < ε)
    (hgap : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ d, ε ≤ gap d t) :
    ∃ d, ∀ᶠ t in 𝓝[>] (0 : ℝ), ε ≤ gap d t := by
  by_contra h
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ d, gap d t < ε := by
    apply eventually_all.mpr
    intro d
    exact (hstable d).resolve_left (fun hd => h ⟨d, hd⟩)
  obtain ⟨t, ⟨d, hd⟩, hs⟩ := (hgap.and hsmall).exists
  exact (not_lt_of_ge hd) (hs d)

/-- A smooth strip and eventual signed-gap stability give the real
coefficient border rank of the bilinear limit. No continuity of the mixed
derivatives is required at the zero-tilt boundary. -/
theorem mem_rankClosure_of_positive_smooth_strip
    [BaireSpace ((I → ℝ) × ((J → ℝ) × V))]
    (selected : (I → ℝ) → (J → ℝ) → V → ℝ → L → ℝ)
    (target : I × (J × L) → ℝ) (r : ℕ)
    (X : Set (I → ℝ)) (Y : Set (J → ℝ)) (W : Set V)
    (hX : IsOpen X) (hY : IsOpen Y) (hW : IsOpen W)
    (hne : (X ×ˢ (Y ×ˢ W)).Nonempty)
    (hconv : ∀ x ∈ X, ∀ y ∈ Y, ∀ v ∈ W, ∀ k,
      Tendsto (fun t => selected x y v t k) (𝓝[>] (0 : ℝ))
        (𝓝 (bilinearValue target x y k)))
    (hsmooth : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ X, ∀ y ∈ Y, ∀ v ∈ W,
      ContDiffAt ℝ ((1 : ℕ∞ω) + 1)
        (fun w : (I → ℝ) × ((J → ℝ) × V) => selected w.1 w.2.1 w.2.2 t) (x, y, v))
    (hrank : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ X, ∀ y ∈ Y, ∀ v ∈ W,
      CoefficientRankAtMost (mixedError selected x y v t) r)
    (hstable : let err := fun x y v t k => selected x y v t k - bilinearValue target x y k
      ∀ (p : ↥(X ×ˢ (Y ×ˢ W))) (e : I × (J × L)) (s : Bool) (ε : ℝ),
        (∀ᶠ t in 𝓝[>] (0 : ℝ), ε ≤ signedGapSign s *
          mixedError err p.val.1 p.val.2.1 p.val.2.2 t e) ∨
        ∀ᶠ t in 𝓝[>] (0 : ℝ), signedGapSign s *
          mixedError err p.val.1 p.val.2.1 p.val.2.2 t e < ε) :
    target ∈ closure {M | CoefficientRankAtMost M r} := by
  let P := X ×ˢ (Y ×ˢ W)
  let err := fun x y v t k => selected x y v t k - bilinearValue target x y k
  have hP : IsOpen P := hX.prod (hY.prod hW)
  have hfixed : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ X, ∀ y ∈ Y, ∀ v ∈ W, ∀ k,
      ContDiffAt ℝ ((1 : ℕ∞ω) + 1)
        (fun w : (I → ℝ) × (J → ℝ) => selected w.1 w.2 v t k) (x, y) := by
    filter_upwards [hsmooth] with t ht
    intro x hx y hy v hv k
    have hvary : ContDiff ℝ ((1 : ℕ∞ω) + 1)
        (fun w : (I → ℝ) × (J → ℝ) => (w.1, w.2, v)) :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    have hs := (ht x hx y hy v hv).comp (x, y) hvary.contDiffAt
    exact (contDiffAt_apply ℝ ℝ k (selected x y v t)).comp (x, y) hs
  have hcontinuous : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ e, Continuous fun p : P =>
      mixedError err p.val.1 p.val.2.1 p.val.2.2 t e := by
    filter_upwards [hsmooth] with t ht
    intro e
    have hab : ContDiff ℝ ((1 : ℕ∞ω) + 1)
        (fun w : (I → ℝ) × ((J → ℝ) × V) => (w.1, w.2.1)) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have hb : ContDiff ℝ ((1 : ℕ∞ω) + 1)
        (fun w : (I → ℝ) × ((J → ℝ) × V) => fun k => bilinearValue target w.1 w.2.1 k) :=
      contDiff_pi.mpr (fun k => (contDiff_bilinearValue_at_output target k).comp hab)
    exact (continuousOn_mixedError_of_contDiffAt_two err t e hP
      (fun p hp => (ht _ hp.1 _ hp.2.1 _ hp.2.2).sub hb.contDiffAt)).domRestrict
  refine mem_rankClosure_of_selected_mixed_derivatives selected target r X Y W hconv ?_ hrank ?_
  · filter_upwards [hfixed] with t ht
    intro x hx y hy v hv e
    apply coordinateSlice_derivatives_of_contDiffAt_two
    have hnear : ∀ᶠ w in 𝓝 (x, y), w ∈ X ×ˢ Y := (hX.prod hY).mem_nhds ⟨hx, hy⟩
    exact hnear.mono (fun w hw => ht w.1 hw.1 w.2 hw.2 v hv e.2.2)
  · intro _ ε hε hgap
    let good : Set ℝ := {t | ∀ e, Continuous fun p : P =>
      mixedError err p.val.1 p.val.2.1 p.val.2.2 t e}
    have hgood : good ∈ 𝓝[>] (0 : ℝ) := hcontinuous
    let tails (n : ℕ) := positiveTiltTails n ∩ good
    have htails (n : ℕ) : tails n ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem (positiveTiltTails_mem n) hgood
    refine nonempty_signedGapRectangle_of_stabilization_on_tails err X Y W hP hne
      Subset.rfl tails htails ε hε (fun e _ _ ht => ht.2 e) ?_ ?_
    · intro p
      let D := (I × (J × L)) × Bool
      let gap (d : D) (t : ℝ) := signedGapSign d.2 *
        mixedError err p.val.1 p.val.2.1 p.val.2.2 t d.1
      have hsign : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ d : D, ε ≤ gap d t := by
        filter_upwards [hgap] with t ht
        obtain ⟨e, he⟩ := ht p.val.1 p.property.1 p.val.2.1 p.property.2.1
          p.val.2.2 p.property.2.2
        change ε ≤ |mixedError err p.val.1 p.val.2.1 p.val.2.2 t e| at he
        rcases le_total 0 (mixedError err p.val.1 p.val.2.1 p.val.2.2 t e) with hge | hle
        · exact ⟨(e, true), by simpa [gap, signedGapSign, abs_of_nonneg hge] using he⟩
        · exact ⟨(e, false), by simpa [gap, signedGapSign, abs_of_nonpos hle] using he⟩
      obtain ⟨d, hd⟩ := signed_gap_eventually gap ε (fun d => hstable p d.1 d.2 ε) hsign
      obtain ⟨n, hn⟩ := exists_positiveTiltTails_subset hd
      exact ⟨d.1, d.2, n, fun t ht => hn ht.1⟩
    · intro e s x y v a b c d hab hcd hrect
      filter_upwards [hfixed] with t ht
      let put (w : ℝ × ℝ) := (Function.update x e.1 w.1, Function.update y e.2.1 w.2, v)
      have hput : Continuous put := by
        unfold put
        exact ((continuous_const (y := x)).update e.1 continuous_fst).prodMk
          (((continuous_const (y := y)).update e.2.1 continuous_snd).prodMk (continuous_const (y := v)))
      have hS : IsOpen (put ⁻¹' P) := hP.preimage hput
      refine RectangleRegular.of_contDiffAt_two
        (f := fun u => signedGapSign s * coordinateSlice err e x y v t u.1 u.2) hS hab.le hcd.le
        (fun w hw => hrect w.1 hw.1 w.2 hw.2) ?_
      intro w hw
      have hxyv : put w ∈ P := hw
      have hlocal := ht _ hxyv.1 _ hxyv.2.1 _ hxyv.2.2 e.2.2
      exact contDiffAt_const.mul (contDiffAt_coordinateSlice err e x y v t w
        (hlocal.sub (contDiff_bilinearValue_at_output target e.2.2).contDiffAt))

end MatrixComplexity.MatrixProductVerification
