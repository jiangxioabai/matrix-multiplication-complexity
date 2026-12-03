import MatrixComplexityLean.VerificationBorderLimit
import MatrixComplexityLean.VerificationGapSelection
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Basic

/-!
# Coordinate rectangles for signed mixed derivative gaps

Pointwise stabilization of a signed coefficient, together with continuity in the base point,
gives a fixed coefficient and an open patch on which its gap persists. A closed coordinate
rectangle in this patch supplies the data for the four-corner argument.
-/

namespace MatrixComplexity.MatrixProductVerification

open Filter Set
open scoped Topology

private theorem exists_Icc_subset_of_mem_nhds {U : Set ℝ} {x : ℝ} (hU : U ∈ 𝓝 x) :
    ∃ a b, a < x ∧ x < b ∧ Icc a b ⊆ U := by
  obtain ⟨lo, hi, hx, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨a, hloa, hax⟩ := exists_between hx.1
  obtain ⟨b, hxb, hbhi⟩ := exists_between hx.2
  exact ⟨a, b, hax, hxb, fun _ hz => hsub ⟨hloa.trans_le hz.1, hz.2.trans_lt hbhi⟩⟩

variable {I J L V T : Type*} [DecidableEq I] [DecidableEq J]

/-- At a fixed tilt, any nonempty open patch contains a closed rectangle varying only the
specified left and right input coordinates. Both sides have positive length. -/
theorem exists_fixedTilt_coordinateRectangle_of_isOpen [TopologicalSpace V]
    {P : Set ((I → ℝ) × ((J → ℝ) × V))} (hP : IsOpen P) (hPne : P.Nonempty)
    (i : I) (j : J) :
    ∃ (x : I → ℝ) (y : J → ℝ) (v : V) (a b c d : ℝ),
      a < x i ∧ x i < b ∧ c < y j ∧ y j < d ∧
      ∀ u ∈ Icc a b, ∀ w ∈ Icc c d,
        (Function.update x i u, Function.update y j w, v) ∈ P := by
  obtain ⟨⟨x, y, v⟩, hp⟩ := hPne
  let slice (z : ℝ × ℝ) : (I → ℝ) × ((J → ℝ) × V) :=
    (Function.update x i z.1, Function.update y j z.2, v)
  have hleft : Continuous (fun z : ℝ × ℝ => Function.update x i z.1) :=
    (continuous_const : Continuous (fun _ : ℝ × ℝ => x)).update i continuous_fst
  have hright : Continuous (fun z : ℝ × ℝ => Function.update y j z.2) :=
    (continuous_const : Continuous (fun _ : ℝ × ℝ => y)).update j continuous_snd
  have hslice : Continuous slice := hleft.prodMk (hright.prodMk continuous_const)
  have hx : (x i, y j) ∈ slice ⁻¹' P := by
    simpa only [mem_preimage, slice, Function.update_eq_self] using hp
  obtain ⟨U, hU, W, hW, hsub⟩ := mem_nhds_prod_iff.mp ((hP.preimage hslice).mem_nhds hx)
  obtain ⟨a, b, hax, hxb, hUsub⟩ := exists_Icc_subset_of_mem_nhds hU
  obtain ⟨c, d, hcy, hyd, hWsub⟩ := exists_Icc_subset_of_mem_nhds hW
  exact ⟨x, y, v, a, b, c, d, hax, hxb, hcy, hyd,
    fun u hu w hw => hsub (show (u, w) ∈ U ×ˢ W from ⟨hUsub hu, hWsub hw⟩)⟩

/-- Updating the slice's base coordinates changes its point of evaluation. A constant sign
passes through both derivatives. -/
theorem mixedError_signed_coordinateSlice
    (error : (I → ℝ) → (J → ℝ) → V → T → L → ℝ)
    (e : I × (J × L)) (x : I → ℝ) (y : J → ℝ) (v : V) (t : T) (s u w : ℝ) :
    deriv (fun b => deriv (fun a => s * coordinateSlice error e x y v t a b) u) w =
      s * mixedError error (Function.update x e.1 u) (Function.update y e.2.1 w) v t e := by
  simp only [mixedError, coordinateSlice, Function.update_self, Function.update_idem,
    deriv_const_mul_field]

/-- The two signs used to turn an absolute coefficient gap into a one-sided bound. -/
noncomputable def signedGapSign (positive : Bool) : ℝ := if positive then 1 else -1

/-- A positive fixed signed gap can be obtained on a coordinate rectangle when each point
eventually keeps one signed coefficient gap. The hypotheses give continuity of the mixed
coefficients on the open domain and eventual regularity on its closed coordinate rectangles. -/
theorem nonempty_signedGapRectangle_of_stabilization_on_tails
    [Finite I] [Finite J] [Finite L] [TopologicalSpace V]
    [BaireSpace ((I → ℝ) × ((J → ℝ) × V))]
    (error : (I → ℝ) → (J → ℝ) → V → T → L → ℝ)
    (X : Set (I → ℝ)) (Y : Set (J → ℝ)) (W : Set V) {l : Filter T}
    {P : Set ((I → ℝ) × ((J → ℝ) × V))} (hP : IsOpen P) (hPne : P.Nonempty)
    (hPbox : P ⊆ X ×ˢ (Y ×ˢ W)) (tails : ℕ → Set T) (htails : ∀ n, tails n ∈ l)
    (ε : ℝ) (hε : 0 < ε)
    (hcontinuous : ∀ e n, ∀ t ∈ tails n, Continuous fun p : P =>
      mixedError error p.val.1 p.val.2.1 p.val.2.2 t e)
    (hstable : ∀ p : P, ∃ (e : I × (J × L)) (s : Bool) (n : ℕ),
      ∀ t ∈ tails n, ε ≤ signedGapSign s *
        mixedError error p.val.1 p.val.2.1 p.val.2.2 t e)
    (hregular : ∀ (e : I × (J × L)) (s : Bool) (x : I → ℝ) (y : J → ℝ) (v : V)
      (a b c d : ℝ), a < b → c < d →
      (∀ u ∈ Icc a b, ∀ w ∈ Icc c d,
        (Function.update x e.1 u, Function.update y e.2.1 w, v) ∈ P) →
      ∀ᶠ t in l, RectangleRegular
        (fun u w => signedGapSign s * coordinateSlice error e x y v t u w) a b c d) :
    Nonempty (SignedGapRectangle error X Y W l) := by
  let _ : BaireSpace P := hP.baireSpace
  obtain ⟨p, hp⟩ := hPne
  let _ : Nonempty P := ⟨⟨p, hp⟩⟩
  let gap (es : (I × (J × L)) × Bool) (t : T) (p : P) : ℝ :=
    signedGapSign es.2 * mixedError error p.val.1 p.val.2.1 p.val.2.2 t es.1
  obtain ⟨⟨e, s⟩, n, U, hU, hUne, hbound⟩ := exists_open_uniform_signed_gap_on_tails tails gap ε
    (fun es n t ht => continuous_const.mul (hcontinuous es.1 n t ht)) (by
      intro p
      obtain ⟨e, s, n, hs⟩ := hstable p
      exact ⟨(e, s), n, hs⟩)
  let Q : Set ((I → ℝ) × ((J → ℝ) × V)) := Subtype.val '' U
  have hQ : IsOpen Q := hP.isOpenMap_subtype_val U hU
  have hQne : Q.Nonempty := hUne.image Subtype.val
  obtain ⟨x, y, v, a, b, c, d, hax, hxb, hcy, hyd, hrect⟩ :=
    exists_fixedTilt_coordinateRectangle_of_isOpen hQ hQne e.1 e.2.1
  have hrectP (u : ℝ) (hu : u ∈ Icc a b) (w : ℝ) (hw : w ∈ Icc c d) :
      (Function.update x e.1 u, Function.update y e.2.1 w, v) ∈ P := by
    obtain ⟨q, _, hval⟩ := hrect u hu w hw
    rw [← hval]
    exact q.property
  have hx : x e.1 ∈ Icc a b := ⟨hax.le, hxb.le⟩
  have hy : y e.2.1 ∈ Icc c d := ⟨hcy.le, hyd.le⟩
  refine ⟨{
    coefficient := e
    leftBase := x
    rightBase := y
    tilt := v
    tilt_mem := (hPbox (hrectP _ hx _ hy)).2.2
    a := a
    b := b
    c := c
    d := d
    left_nonempty := hax.trans hxb
    right_nonempty := hcy.trans hyd
    left_mem := fun u hu => (hPbox (hrectP u hu _ hy)).1
    right_mem := fun w hw => (hPbox (hrectP _ hx w hw)).2.1
    sign := signedGapSign s
    gap := ε
    gap_pos := hε
    regular := hregular e s x y v a b c d (hax.trans hxb) (hcy.trans hyd) hrectP
    gap_le := ?_
  }⟩
  filter_upwards [htails n] with t ht
  intro u hu w hw
  rw [mixedError_signed_coordinateSlice]
  obtain ⟨q, hq, hval⟩ := hrect u ⟨hu.1.le, hu.2.le⟩ w ⟨hw.1.le, hw.2.le⟩
  have hgap := hbound q hq t ht
  change ε ≤ signedGapSign s * mixedError error q.val.1 q.val.2.1 q.val.2.2 t e at hgap
  rw [hval] at hgap
  exact hgap

/-- The signed gap rectangle principle with continuity for every parameter.
The tail version also applies when smoothness is only known close to the
boundary of the parameter domain. -/
theorem nonempty_signedGapRectangle_of_stabilization
    [Finite I] [Finite J] [Finite L] [TopologicalSpace V]
    [BaireSpace ((I → ℝ) × ((J → ℝ) × V))]
    (error : (I → ℝ) → (J → ℝ) → V → T → L → ℝ)
    (X : Set (I → ℝ)) (Y : Set (J → ℝ)) (W : Set V) {l : Filter T}
    {P : Set ((I → ℝ) × ((J → ℝ) × V))} (hP : IsOpen P) (hPne : P.Nonempty)
    (hPbox : P ⊆ X ×ˢ (Y ×ˢ W)) (tails : ℕ → Set T) (htails : ∀ n, tails n ∈ l)
    (ε : ℝ) (hε : 0 < ε)
    (hcontinuous : ∀ e t, Continuous fun p : P =>
      mixedError error p.val.1 p.val.2.1 p.val.2.2 t e)
    (hstable : ∀ p : P, ∃ (e : I × (J × L)) (s : Bool) (n : ℕ),
      ∀ t ∈ tails n, ε ≤ signedGapSign s *
        mixedError error p.val.1 p.val.2.1 p.val.2.2 t e)
    (hregular : ∀ (e : I × (J × L)) (s : Bool) (x : I → ℝ) (y : J → ℝ) (v : V)
      (a b c d : ℝ), a < b → c < d →
      (∀ u ∈ Icc a b, ∀ w ∈ Icc c d,
        (Function.update x e.1 u, Function.update y e.2.1 w, v) ∈ P) →
      ∀ᶠ t in l, RectangleRegular
        (fun u w => signedGapSign s * coordinateSlice error e x y v t u w) a b c d) :
    Nonempty (SignedGapRectangle error X Y W l) :=
  nonempty_signedGapRectangle_of_stabilization_on_tails error X Y W hP hPne hPbox
    tails htails ε hε (fun e _ t _ => hcontinuous e t) hstable hregular

end MatrixComplexity.MatrixProductVerification
