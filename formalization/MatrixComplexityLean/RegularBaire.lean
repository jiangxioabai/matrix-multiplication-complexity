import MatrixComplexityLean.RegularForms

/-! # A countable covering principle for definable subsets of open sets -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- Every nonempty open set has a smaller nonempty open set where
a given predicate is constant. -/
def Homogeneous (L : Language.{0,0}) [L.Structure ℝ] (X : Type) :=
  ∀ p : Vec X → Prop, Form L p → ∀ U : Set (Vec X), IsOpen U → U.Nonempty →
    ∃ V : Set (Vec X), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ∀ x ∈ V, ∀ y ∈ V, p x ↔ p y

theorem Homogeneous.inside (d : Homogeneous L X) {p : Vec X → Prop} (hp : Form L p)
    {U : Set (Vec X)} (ho : IsOpen U) (hn : U.Nonempty)
    (hc : U ⊆ closure {x | p x}) :
    ∃ V : Set (Vec X), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ∀ x ∈ V, p x := by
  obtain ⟨V,hV,⟨a,ha⟩,hu,h⟩ := d p hp U ho hn
  obtain ⟨b,hb,hp'⟩ := (mem_closure_iff.mp (hc (hu ha))) V hV ha
  exact ⟨V,hV,⟨a,ha⟩,hu,fun x hx => (h x hx b hb).mpr hp'⟩

theorem Homogeneous.cover (d : Homogeneous L X) {A : Type} [Countable A]
    (p : A → Vec X → Prop) (hp : ∀ a, Form L (p a))
    {U : Set (Vec X)} (ho : IsOpen U) (hn : U.Nonempty)
    (hc : ∀ x ∈ U, ∃ a, p a x) :
    ∃ (a : A) (V : Set (Vec X)), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ∀ x ∈ V, p a x := by
  let s : Option A → Set (Vec X) := fun i => Option.elim i Uᶜ (fun a => closure {x | p a x})
  have hs : ∀ a, IsClosed (s a)
    | none => ho.isClosed_compl
    | some _ => isClosed_closure
  have he : ⋃ a, s a = univ := by
    apply eq_univ_of_forall
    intro x
    rw [mem_iUnion]
    by_cases hx : x ∈ U
    · obtain ⟨a,ha⟩ := hc x hx
      exact ⟨some a,subset_closure ha⟩
    exact ⟨none,hx⟩
  obtain ⟨x,hx,h⟩ := (dense_iUnion_interior_of_closed hs he).inter_open_nonempty U ho hn
  obtain ⟨a,ha⟩ := mem_iUnion.mp h
  cases a with
  | none => exact ((show x ∉ U from interior_subset ha) hx).elim
  | some a =>
    obtain ⟨V,hV,hnV,hsub,ht⟩ := d.inside (hp a) (ho.inter isOpen_interior) ⟨x,hx,ha⟩
      (inter_subset_right.trans interior_subset)
    exact ⟨a,V,hV,hnV,hsub.trans inter_subset_left,ht⟩

theorem Homogeneous.transfer (d : Homogeneous L X) (e : X ≃ Y) : Homogeneous L Y := by
  let H : Vec Y ≃ₜ Vec X := (Homeomorph.piCongrLeft (Y:=fun _ => ℝ) e).symm
  intro p hp U ho hn
  have hr : Form L fun x => p (H.symm x) := by
    apply hp.pull
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    have hs : (fun x => H.symm x (e j)) = (fun x : Vec X => x j) :=
      funext fun x => Homeomorph.piCongrLeft_apply_apply (Y:=fun _ => ℝ) e x j
    rw [hs]
    exact coord L j
  have hne : (H.symm ⁻¹' U).Nonempty := by
    obtain ⟨z,hz⟩ := hn
    exact ⟨H z,by simpa⟩
  obtain ⟨V,hV,hm,hsub,h⟩ := d _ hr _ (ho.preimage H.symm.continuous) hne
  refine ⟨H.symm '' V,H.symm.isOpenMap _ hV,hm.image _,image_subset_iff.mpr hsub,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact h x hx y hy

end MatrixComplexity.Tame.Regular
