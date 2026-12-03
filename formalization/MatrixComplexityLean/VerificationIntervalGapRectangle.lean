import MatrixComplexityLean.VerificationSignedRectangle
import MatrixComplexityLean.VerificationSignStabilization

/-!
# Selecting a signed-gap rectangle from finite interval fibers

One-variable finite interval decomposition makes a signed coefficient
stable at each fixed input and tilt direction. Continuity and the Baire
property then make that gap uniform on an open patch.
-/

namespace MatrixComplexity.MatrixProductVerification

open Filter Set
open scoped Topology

variable {I J L V : Type*} [Finite I] [Finite J] [Finite L] [DecidableEq I] [DecidableEq J]
  [TopologicalSpace V] [BaireSpace ((I → ℝ) × ((J → ℝ) × V))]

/-- If each signed-gap fiber at a fixed base point has a finite interval
decomposition, it suffices to know that there is some large absolute gap
at every point of the smooth strip. -/
theorem nonempty_signedGapRectangle_of_finite_interval_fibers
    (error : (I → ℝ) → (J → ℝ) → V → ℝ → L → ℝ)
    (X : Set (I → ℝ)) (Y : Set (J → ℝ)) (W : Set V)
    {P : Set ((I → ℝ) × ((J → ℝ) × V))} (hP : IsOpen P) (hPne : P.Nonempty)
    (hPbox : P ⊆ X ×ˢ (Y ×ˢ W)) (ε : ℝ) (hε : 0 < ε)
    (hcontinuous : ∀ e t, Continuous fun p : P =>
      mixedError error p.val.1 p.val.2.1 p.val.2.2 t e)
    (hfinite : ∀ (p : P) (e : I × (J × L)) (s : Bool),
      ∃ B : Finset (Set ℝ), (∀ Q ∈ B, OrdConnected Q) ∧
        ∀ t, ε ≤ signedGapSign s * mixedError error p.val.1 p.val.2.1 p.val.2.2 t e ↔
          ∃ Q ∈ B, t ∈ Q)
    (hgap : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p : P,
      ∃ e, ε ≤ |mixedError error p.val.1 p.val.2.1 p.val.2.2 t e|)
    (hregular : ∀ (e : I × (J × L)) (s : Bool) (x : I → ℝ) (y : J → ℝ) (v : V)
      (a b c d : ℝ), a < b → c < d →
      (∀ u ∈ Icc a b, ∀ w ∈ Icc c d,
        (Function.update x e.1 u, Function.update y e.2.1 w, v) ∈ P) →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), RectangleRegular
        (fun u w => signedGapSign s * coordinateSlice error e x y v t u w) a b c d) :
    Nonempty (SignedGapRectangle error X Y W (𝓝[>] (0 : ℝ))) := by
  refine nonempty_signedGapRectangle_of_stabilization error X Y W hP hPne hPbox
    positiveTiltTails positiveTiltTails_mem ε hε hcontinuous ?_ hregular
  intro p
  let E := (I × (J × L)) × Bool
  let gap (c : E) (t : ℝ) := signedGapSign c.2 *
    mixedError error p.val.1 p.val.2.1 p.val.2.2 t c.1
  let S (c : E) : Set ℝ := {t | ε ≤ gap c t}
  choose B hB hcover using fun c : E => hfinite p c.1 c.2
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ c, t ∈ S c := by
    filter_upwards [hgap] with t ht
    obtain ⟨e, he⟩ := ht p
    rcases le_total 0 (mixedError error p.val.1 p.val.2.1 p.val.2.2 t e) with hnonneg | hnonpos
    · refine ⟨(e, true), ?_⟩
      simpa [S, gap, signedGapSign, abs_of_nonneg hnonneg] using he
    · refine ⟨(e, false), ?_⟩
      simpa [S, gap, signedGapSign, abs_of_nonpos hnonpos] using he
  obtain ⟨c, hc⟩ := exists_eventually_mem_of_finite_interval_cover S B hB hcover hall
  obtain ⟨n, hn⟩ := exists_positiveTiltTails_subset hc
  exact ⟨c.1, c.2, n, fun t ht => hn ht⟩

end MatrixComplexity.MatrixProductVerification
