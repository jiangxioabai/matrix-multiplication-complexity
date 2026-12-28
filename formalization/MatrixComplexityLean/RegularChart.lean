import MatrixComplexityLean.RegularGaps

/-! # Exceptional times in the grouped coordinates of a verification circuit -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

variable {I J D E : Type} [Fintype I] [Fintype J] [Fintype D] [Fintype E]

abbrev Base (I J D : Type) := I ⊕ J ⊕ D

def blocks (I J D : Type) : Vec (Base I J D) ≃ₜ BlockSpace I J D :=
  Homeomorph.sumArrowHomeomorphProdArrow.trans
    (Homeomorph.prodCongr (Homeomorph.refl _) Homeomorph.sumArrowHomeomorphProdArrow)

def slot : Base I J D → BlockVars I J D :=
  Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inl))

theorem pack_slots (z : Vec (BlockVars I J D)) :
    pack (blocks I J D (z ∘ slot)) (z (.inr (.inr ()))) = z := by
  funext i
  rcases i with (i|j)|(d|⟨⟩) <;> rfl

theorem pack_base (x : Vec (Base I J D)) (t : ℝ) :
    pack (blocks I J D x) t ∘ slot = x := by
  funext i
  rcases i with i|j|d <;> rfl

theorem pack_smooth (t : ℝ) :
    ContDiff ℝ ((1 : ℕ∞ω)+1) (fun w : BlockSpace I J D => pack w t) := by
  apply contDiff_pi.mpr
  rintro ((i|j)|(d|u))
  · exact (contDiff_apply ℝ ℝ i).comp contDiff_fst
  · exact (contDiff_apply ℝ ℝ j).comp (contDiff_fst.comp contDiff_snd)
  · exact (contDiff_apply ℝ ℝ d).comp (contDiff_snd.comp contDiff_snd)
  · exact contDiff_const

variable [DecidableEq (BlockVars I J D)]
  {g : Vec (BlockVars I J D) → Vec E} {τ : ℝ}

def bad (g : Vec (BlockVars I J D) → Vec E) (τ : ℝ)
    (x : Vec (Base I J D)) (t : ℝ) := t ∈ Ioo 0 τ ∧ pack (blocks I J D x) t ∉ smoothLocus g

theorem bad_def (F : ExpField L) (hg : DefinableMap L univ g) : Fiber L (bad g τ) := by
  let A := Base I J D ⊕ Unit
  have ht := coord L (X:=A) (.inr ())
  have hp : DefinableMap L univ
      (fun z : Vec A => pack (blocks I J D (z ∘ Sum.inl)) (z (.inr ()))) := by
    rintro ((i|j)|(d|u))
    · exact coord L (X:=A) (.inl (.inl i))
    · exact coord L (X:=A) (.inl (.inr (.inl j)))
    · exact coord L (X:=A) (.inl (.inr (.inr d)))
    · exact ht
  exact ((smaller F (val L 0) ht).and (smaller F ht (val L τ))).and
    ((smooth_def F hg).neg.pull hp)

theorem bad_thin (F : ExpField L) (o : OMinimal L) (hg : DefinableMap L univ g)
    (V : Set (Vec (Base I J D))) (ho : IsOpen V) (hn : V.Nonempty)
    (q : Window) (h : ∀ x ∈ V, ∀ t ∈ band q, bad g τ x t) : False := by
  let W := {z : Vec (BlockVars I J D) | z ∘ slot ∈ V ∧ z (.inr (.inr ())) ∈ band q}
  have hw : IsOpen W := (ho.preimage (continuous_pi fun i => continuous_apply (slot i))).inter
    (isOpen_Ioo.preimage (continuous_apply _))
  have hw' : W.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨t,ht⟩ := band_nonempty q
    exact ⟨pack (blocks I J D x) t,by rwa [pack_base],ht⟩
  obtain ⟨W',_,⟨z,hz⟩,hs,hgood⟩ := smooth_generic F o hg W hw hw'
  have hb := (h _ (hs hz).1 _ (hs hz).2).2
  rw [pack_slots] at hb
  exact hb (hgood _ hz)

theorem good_chart (F : ExpField L) (o : OMinimal L) (hg : DefinableMap L univ g)
    (U : Set (BlockSpace I J D)) (ho : IsOpen U) (hn : U.Nonempty) (τ : ℝ) :
    ∃ (V : Set (BlockSpace I J D)) (n : ℕ) (a : BlockSpace I J D → Vec (Fin n)),
      IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ (∀ i, ContinuousOn (fun x => a x i) V) ∧
      (∀ x ∈ V, ∀ i, 0 < a x i) ∧
      ∀ x ∈ V, ∀ t ∈ Ioo 0 τ, (∀ i, a x i ≠ t) →
        ContDiffAt ℝ ((1 : ℕ∞ω)+1) (fun w => g (pack w t)) x := by
  let H := blocks I J D
  have he : (H ⁻¹' U).Nonempty := hn.preimage H.surjective
  obtain ⟨S,n,a,hS,hm,hsub,hc,ha⟩ :=
    (bad_def (τ:=τ) F hg).uniform F o (bad_thin F o hg) (ho.preimage H.continuous) he
  refine ⟨H '' S,n,a ∘ H.symm,H.isOpenMap _ hS,hm.image _,image_subset_iff.mpr hsub,?_,?_,?_⟩
  · intro i
    exact (hc i).comp H.symm.continuous.continuousOn (by
      rintro _ ⟨x,hx,rfl⟩
      simp [hx])
  · rintro _ ⟨x,hx,rfl⟩ i
    simpa only [Function.comp_apply,H.symm_apply_apply] using
      ((ha x hx).2 _ |>.mpr ⟨i,rfl⟩).1.1
  rintro _ ⟨x,hx,rfl⟩ t ht h
  have hs : pack (H x) t ∈ smoothLocus g := by
    by_contra hn'
    obtain ⟨i,hi⟩ := (ha x hx).2 t |>.mp ⟨ht,hn'⟩
    exact h i (by simpa using hi)
  exact (smooth_at hs).comp (H x) (pack_smooth t).contDiffAt

end MatrixComplexity.Tame.Regular
