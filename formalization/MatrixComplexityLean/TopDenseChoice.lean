import MatrixComplexityLean.RegularCylinders
import MatrixComplexityLean.RegularTags
import MatrixComplexityLean.TopDefinableBarrier

/-! # Definable choice and a fixed auxiliary slice of a smooth strip -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]

open FirstOrder Tame ReverseCompiler
open scoped ContDiff
variable {M : Language.{0,0}} [M.Structure ℝ] {Z : Type}


/-- Definable Skolem functions over an o-minimal expansion of the ordered
real field. This form chooses from a finite disjoint union of fibers.
The first block contains a one-hot code, all zero for an empty fiber.
It follows from definable choice by attaching these finite tags. -/
def TaggedChoice : Prop :=
  ∀ (M : Language.{0,0}) [M.Structure ℝ], ExpField M → OMinimal M →
    ∀ {Z H E : Type} [Fintype Z] [Fintype H] [Fintype E]
      (R : H → Data Z → Data E → Prop),
    (∀ i, Form M fun p : Data (Z ⊕ E) => R i (p ∘ Sum.inl) (p ∘ Sum.inr)) →
    ∃ g : Data Z → Data (H ⊕ E), DefinableMap M univ g ∧
      (∀ x i, g x (.inl i) = 0 ∨ g x (.inl i) = 1) ∧
      (∀ x i, g x (.inl i) = 1 → R i x (g x ∘ Sum.inr)) ∧
      ∀ x, (∃ i y, R i x y) → ∃ i, g x (.inl i) = 1

theorem tagged_selection : TaggedChoice := fun _ _ F o => Tame.Regular.tagged_choice F o

variable {H E B : Type} [Fintype H] [Fintype E] [Fintype B]

def auxIn (q : Data (BlockVars I J L)) (a : Data B) :
    Data (BlockVars I J (L ⊕ B)) :=
  Sum.elim (q ∘ Sum.inl) (Sum.elim (Sum.elim (fun k => q (.inr (.inl k))) a)
    (fun k => q (.inr (.inr k))))

theorem pack_aux (x : Data I) (y : Data J) (v : Data L) (t : ℝ) (a : Data B) :
    auxIn (pack (x,y,v) t) a = pack (x,y,Sum.elim v a) t := by
  funext i; rcases i with _|((_ | _)|_) <;> rfl

def attach (a : Data B) (p : BlockSpace I J L) : BlockSpace I J (L ⊕ B) :=
  (p.1,p.2.1,Sum.elim p.2.2 a)

theorem attach_smooth (a : Data B) :
    ContDiff ℝ ((1 : ℕ∞ω)+1) (attach (I := I) (J := J) (L := L) a) := by
  refine contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_pi.mpr ?_))
  rintro (k|i)
  · exact (contDiff_apply ℝ ℝ k).comp (contDiff_snd.comp contDiff_snd)
  · exact contDiff_const

theorem tag_near {R : Type} [TopologicalSpace R] {g : R → Data (H ⊕ E)} {p : R}
    (hg : ContinuousAt g p) (h : ∀ x i, g x (.inl i) = 0 ∨ g x (.inl i) = 1) :
    ∀ᶠ q in 𝓝 p, ∀ i, g q (.inl i) = g p (.inl i) := by
  refine eventually_all.mpr fun i => ?_
  have hc := (continuous_apply (.inl i : H ⊕ E)).continuousAt.comp hg
  rcases h p i with he|he
  · filter_upwards [hc.eventually_ne (show g p (.inl i) ≠ 1 by simp [he])] with q hq
    exact ((h _ _).resolve_right hq).trans he.symm
  · filter_upwards [hc.eventually_ne (show g p (.inl i) ≠ 0 by simp [he])] with q hq
    exact ((h _ _).resolve_left hq).trans he.symm

/-- On a smooth band a discrete tag is locally constant. Density in the
auxiliary variables rules out a zero tag everywhere on that band. -/
theorem choose_strip (F : ExpField M) (om : OMinimal M)
    (R : H → Data (BlockVars I J (L ⊕ B)) → Data E → Prop)
    (hR : ∀ i, Form M fun p : Data (BlockVars I J (L ⊕ B) ⊕ E) =>
      R i (p ∘ Sum.inl) (p ∘ Sum.inr))
    {U : Set (Data (I ⊕ J))} {D : Set (Data B)}
    (ho : IsOpen U) (hn : U.Nonempty) (hd : IsOpen D) (hne : D.Nonempty)
    (hcov : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y, Sum.elim x y ∈ U → ∀ v : Data L,
      ∀ V : Set (Data B), IsOpen V → V.Nonempty → V ⊆ D →
      ∃ a ∈ V, ∃ i z, R i (pack (x,y,Sum.elim v a) t) z) :
    ∃ (a : Data B) (s : Data (BlockVars I J L) → Data E)
      (X : Set (Data I)) (Y : Set (Data J)) (W : Set (Data L)), DefinableMap M univ s ∧
      IsOpen X ∧ IsOpen Y ∧ IsOpen W ∧ (X ×ˢ (Y ×ˢ W)).Nonempty ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ X, ∀ y ∈ Y, ∀ v ∈ W,
        ContDiffAt ℝ ((1 : ℕ∞ω)+1) (fun w => s (pack w t)) (x,y,v) ∧
        ∃ i, ∀ᶠ q in 𝓝 (x,y,v), R i (pack (attach a q) t) (s (pack q t)) := by
  obtain ⟨g,hg,ht,hs,hk⟩ := tagged_selection M F om R hR
  let A := BlockSpace I J (L ⊕ B)
  let Ω := {w : A | Sum.elim w.1 w.2.1 ∈ U ∧ w.2.2 ∘ Sum.inr ∈ D}
  have hΩ : IsOpen Ω := (ho.preimage (read_continuous.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).inter
    (hd.preimage (continuous_pi fun _ => (continuous_apply _).comp
      (continuous_snd.comp continuous_snd)))
  obtain ⟨u,hu⟩ := hn
  obtain ⟨b,hb⟩ := hne
  have he : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by funext i; cases i <;> rfl
  have hw : Ω.Nonempty :=
    ⟨(u ∘ Sum.inl,u ∘ Sum.inr,Sum.elim (0 : Data L) b),by rwa [he],hb⟩
  obtain ⟨X,Y,V,hX,hY,hV,⟨⟨x₀,y₀,v₀⟩,hx₀,hy₀,hv₀⟩,hsub,hsm⟩ :=
    CylindricalC2.smooth_strip (Tame.Regular.cylinders F om) hg hΩ hw zero_lt_one
  let a : Data B := v₀ ∘ Sum.inr
  let W := {v : Data L | Sum.elim v a ∈ V}
  have hW : IsOpen W := hV.preimage (read_continuous.comp (continuous_id.prodMk continuous_const))
  have hw₀ : Sum.elim (v₀ ∘ Sum.inl) a = v₀ := by funext i; cases i <;> rfl
  let s (q : Data (BlockVars I J L)) := g (auxIn q a) ∘ Sum.inr
  have ha : DefinableMap M univ (fun q : Data (BlockVars I J L) => auxIn q a) := by
    rintro (i | ((j|k)|z))
    · exact DefinableFun.proj M
    · exact DefinableFun.proj M
    · exact M.definableFun_const _ (mem_univ _)
    · exact DefinableFun.proj M
  refine ⟨a,s,X,Y,W,fun i => (hg (.inr i)).comp ha,hX,hY,hW,
    ⟨(x₀,y₀,v₀ ∘ Sum.inl),hx₀,hy₀,show Sum.elim _ _ ∈ V by rwa [hw₀]⟩,?_⟩
  filter_upwards [hsm,hcov] with t hsm' hc
  intro x hx y hy v hv
  let p : A := (x,y,Sum.elim v a)
  have h : p ∈ Ω := hsub ⟨hx,hy,hv⟩
  have hm := hsm' x hx y hy _ hv
  have hj := tag_near hm.continuousAt (fun w => ht (pack w t))
  have eq (q : BlockSpace I J L) : s (pack q t) = g (pack (attach a q) t) ∘ Sum.inr := by
    unfold s
    rw [pack_aux]
    rfl
  constructor
  · have hl : ContDiff ℝ ((1 : ℕ∞ω)+1) (fun x : Data (H ⊕ E) => x ∘ Sum.inr) :=
      contDiff_pi.mpr fun j => contDiff_apply ℝ ℝ (Sum.inr j : H ⊕ E)
    simp_rw [eq]
    have hj := hm.comp (f := attach a) (x,y,v) (attach_smooth a).contDiffAt
    exact hl.contDiffAt.comp (f := fun q => g (pack (attach a q) t)) (x,y,v) hj
  · have hc' : Continuous (fun b : Data B => (x,y,Sum.elim v b)) :=
      continuous_const.prodMk (continuous_const.prodMk
        (read_continuous.comp (continuous_const.prodMk continuous_id)))
    have hm' : a ∈ D := h.2
    obtain ⟨G,hG,hopen,hmem⟩ := mem_nhds_iff.mp (inter_mem (hd.mem_nhds hm')
      (hc'.continuousAt.preimage_mem_nhds hj))
    obtain ⟨b,hb,hbr⟩ := hc x y h.1 v G hopen ⟨_,hmem⟩ (fun _ hx => (hG hx).1)
    obtain ⟨i,hi⟩ := hk _ hbr
    have hp : g (pack p t) (.inl i) = 1 := ((hG hb).2 i).symm.trans hi
    refine ⟨i,?_⟩
    filter_upwards [(attach_smooth a).continuous.continuousAt.preimage_mem_nhds hj] with q hq
    rw [eq]
    exact hs _ _ ((hq i).trans hp)

end MatrixComplexity.BatchedTop1
