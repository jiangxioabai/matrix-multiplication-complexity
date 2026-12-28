import MatrixComplexityLean.RegularFibers
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-! # Closed definable sets with empty interior are null -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

open MeasureTheory

variable {n : ℕ}

def NullThin (L : Language.{0,0}) [L.Structure ℝ] (X : Type) [Fintype X] :=
  ∀ S : Set (Vec X), IsClosed S → Definable univ L S → interior S = ∅ → volume S = 0

theorem empty_iff {A : Type} [TopologicalSpace A] {S : Set A} :
    interior S = ∅ ↔ ∀ U, IsOpen U → U.Nonempty → U ⊆ S → False := by
  constructor
  · intro h U ho hn hs
    exact (hn.mono (interior_maximal hs ho)).ne_empty h
  · intro h
    by_contra he
    exact h _ isOpen_interior (nonempty_iff_ne_empty.mpr he) interior_subset

theorem tail_open {W : Set (Vec (Fin n))} {I : Set ℝ} {S : Set (Vec (Fin (n+1)))}
    (hw : IsOpen W) (hm : W.Nonempty) (hi : IsOpen I) (hn : I.Nonempty)
    (hc : ∀ x ∈ W, ∀ t ∈ I, front t x ∈ S) (h : interior S = ∅) : False := by
  obtain ⟨x,hx⟩ := hm
  obtain ⟨t,ht⟩ := hn
  let D := {y : Vec (Fin (n+1)) | y 0 ∈ I ∧ y ∘ Fin.succ ∈ W}
  have ho : IsOpen D := (hi.preimage (continuous_apply 0)).inter
    (hw.preimage (continuous_pi fun i => continuous_apply i.succ))
  apply empty_iff.mp h D ho ⟨front t x,ht,by simpa [Function.comp_def] using hx⟩
  intro y hy
  simpa using hc _ hy.2 _ hy.1

theorem almost_finite (F : ExpField L) (o : OMinimal L) (ih : NullThin L (Fin n))
    {S : Set (Vec (Fin (n+1)))} (hc : IsClosed S) (hd : Definable univ L S) (hs : interior S = ∅) :
    ∀ᵐ x : Vec (Fin n), {t | front t x ∈ S}.Finite := by
  let R (x : Vec (Fin n)) (t : ℝ) := front t x ∈ S
  have hr : Fiber L R := by
    have hp : Form L fun y => y ∈ S := hd
    exact hp.pull (front_def (coord L (X:=Fin n ⊕ Unit) (.inr ()))
      (y:=fun q => q ∘ Sum.inl) (fun i => coord L (X:=Fin n ⊕ Unit) (.inl i)))
  have hq (q : Window) : ∀ᵐ x : Vec (Fin n), ¬ ∀ t ∈ band q, R x t := by
    let W := {x | ∀ t ∈ band q, R x t}
    have hw : IsClosed W := by
      have he : W = ⋂ t ∈ band q, (fun x => front t x) ⁻¹' S := by ext; simp [W,R]
      rw [he]
      exact isClosed_biInter fun t _ => hc.preimage
        (front_cont.comp (continuous_const.prodMk continuous_id))
    have hz := ih W hw (hr.covers F q) (empty_iff.mpr fun U hu hn hsub =>
      tail_open hu hn isOpen_Ioo (band_nonempty q) (S:=S) (fun x hx => hsub hx) hs)
    rw [ae_iff]
    simpa [W] using hz
  filter_upwards [ae_all_iff.mpr hq] with x hx
  rcases finite_or_band o (S:={t | R x t}) (hr.atPoint x) with h|⟨q,h⟩
  · exact h
  exact (hx q (fun t ht => h ht)).elim

theorem next_null (F : ExpField L) (o : OMinimal L) (ih : NullThin L (Fin n)) :
    NullThin L (Fin (n+1)) := by
  intro S hc hd hs
  let W := (fun p : ℝ × Vec (Fin n) => front p.1 p.2) ⁻¹' S
  have hw : MeasurableSet W := (hc.preimage front_cont).measurableSet
  have he : (volume : Measure (Vec (Fin (n+1)))) S =
      (volume.prod volume) W := by
    have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
      |>.measure_preimage hc.measurableSet.nullMeasurableSet
    symm
    simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,W,
      front,Set.preimage] using! h
  rw [he,Measure.prod_apply_symm hw]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [almost_finite F o ih hc hd hs] with x hx
  exact hx.measure_zero _

end MatrixComplexity.Tame.Regular
