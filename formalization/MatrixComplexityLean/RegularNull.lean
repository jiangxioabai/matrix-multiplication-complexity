import MatrixComplexityLean.RegularMeasure

/-! # Empty interior implies null closure in every finite dimension -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

open MeasureTheory

theorem null_fin (F : ExpField L) (o : OMinimal L) (n : ℕ) :
    NullThin L (Fin n) := by
  induction n with
  | zero =>
    intro S _ _ he
    have hs : S = ∅ := by
      by_contra hn
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hn
      exact empty_iff.mp he Set.univ isOpen_univ univ_nonempty
        (fun y _ => Subsingleton.elim x y ▸ hx)
    rw [hs,measure_empty]
  | succ n ih => exact next_null F o ih

theorem null_thin (F : ExpField L) (o : OMinimal L) (X : Type) [Fintype X] :
    NullThin L X := by
  intro S hc hd hs
  let n := Fintype.card X
  let e : X ≃ Fin n := Fintype.equivFin X
  let H : Vec (Fin n) ≃ₜ Vec X := (Homeomorph.piCongrLeft (Y:=fun _ => ℝ) e).symm
  have hm : volume (H ⁻¹' S) = volume S :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e).symm.measure_preimage
      hc.measurableSet.nullMeasurableSet
  rw [←hm]
  apply null_fin F o n _ (hc.preimage H.continuous)
  · exact hd.preimage_comp e
  apply empty_iff.mpr
  intro U ho hn hu
  exact empty_iff.mp hs (H '' U) (H.isOpenMap _ ho) (hn.image H) (image_subset_iff.mpr hu)

theorem closure_def (F : ExpField L) {S : Set (Vec X)} (hd : Definable univ L S) :
    Definable univ L (closure S) := closed (p:=fun x => x ∈ S) F hd

theorem null_closure (F : ExpField L) (o : OMinimal L) {S : Set (Vec X)}
    (hd : Definable univ L S) (hi : interior S = ∅) : volume (closure S) = 0 := by
  apply null_thin F o X _ isClosed_closure (closure_def F hd)
  apply empty_iff.mpr
  intro U ho hn hsub
  obtain ⟨V,hv,hm,_,h⟩ := (homogeneous F o X).inside (p:=fun x => x ∈ S) hd ho hn hsub
  exact empty_iff.mp hi V hv hm fun _ hx => h _ hx

end MatrixComplexity.Tame.Regular
