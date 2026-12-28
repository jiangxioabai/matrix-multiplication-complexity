import MatrixComplexityLean.RegularInfimum

/-! # Choosing a point even when a fiber omits its lower endpoint -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

variable {R : Vec X → ℝ → Prop}

theorem select_nonneg (F : ExpField L) (o : OMinimal L) (hr : Fiber L R)
    (hb : ∀ x t, R x t → 0 ≤ t) :
    ∃ f : Vec X → ℝ, Fn L f ∧ ∀ x, (∃ t, R x t) → R x (f x) := by
  classical
  obtain ⟨a,ha,he⟩ := select_min F hr hb
  let P (x : Vec X) (t : ℝ) := 0 < t ∧ (1 ≤ t ∨ ¬ R x (a x+t))
  have hp : Fiber L P := by
    let y : Vec (X ⊕ Unit) → Vec X := fun q => q ∘ Sum.inl
    have hy : DefinableMap L univ y := fun i => coord L _
    have ht := coord L (X:=X ⊕ Unit) (.inr ())
    exact (smaller F (val L 0) ht).and ((leq F (val L 1) ht).or
      (hr.pull hy (plus F (bind ha hy) ht)).neg)
  obtain ⟨d,hd,hd'⟩ := select_min F hp (fun _ _ h => h.1.le)
  let f := fun x => if R x (a x) then a x else a x + (1/2:ℝ)*d x
  have hf : Fn L f := branches (hr.pull (f:=id) (fun i => coord L i) ha) ha
    (plus F ha (times F (val L (1/2)) hd))
  refine ⟨f,hf,?_⟩
  intro x hx
  by_cases h : R x (a x)
  · simpa [f,h] using h
  have hglb := he x hx
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), R x (a x + t) := by
    have hdef := hr.pull (f:=fun _ : Vec Unit => x) (fun i => val L _)
      (plus F (val L (a x)) (coord L ()))
    rcases o.stabilizes {t | R x (a x+t)} hdef with ht|ht
    · exact ht
    obtain ⟨n,hn⟩ := short ht
    have hl : a x + step n ≤ a x := by
      apply hglb.2
      intro t ht'
      have ht0 : a x < t := lt_of_le_of_ne (hglb.1 ht') (by rintro e; exact h (e.symm ▸ ht'))
      by_contra! hh
      have hg := hn (t-a x) ⟨by linarith,by linarith⟩
      exact hg (by simpa using ht')
    linarith [step_pos n]
  obtain ⟨n,hn⟩ := short hs
  have hD := hd' x ⟨1,one_pos,Or.inl le_rfl⟩
  have hl : min 1 (step n) ≤ d x := by
    apply hD.2
    rintro t ⟨ht,ht'⟩
    rcases ht' with hh|hh
    · exact (min_le_left ..).trans hh
    exact (min_le_right ..).trans (le_of_not_gt (fun h' => hh (hn t ⟨ht,h'⟩)))
  have hp' := (lt_min zero_lt_one (step_pos n)).trans_le hl
  simp only [f,if_neg h]
  by_contra hbad
  have hu : d x ≤ 1/2 * d x := hD.1 ⟨by linarith,Or.inr hbad⟩
  linarith

theorem select_real (F : ExpField L) (o : OMinimal L) (hr : Fiber L R) :
    ∃ f : Vec X → ℝ, Fn L f ∧ ∀ x, (∃ t, R x t) → R x (f x) := by
  classical
  let P := fun x t => 0 ≤ t ∧ R x t
  let Q := fun x t => 0 ≤ t ∧ R x (0-t)
  have ht := coord L (X:=X ⊕ Unit) (.inr ())
  have hp : Fiber L P := (leq F (val L 0) ht).and hr
  have hq : Fiber L Q := (leq F (val L 0) ht).and
    (hr.pull (f:=fun q => q ∘ Sum.inl) (fun i => coord L _) (minus F (val L 0) ht))
  obtain ⟨a,ha,ha'⟩ := select_nonneg F o hp (fun _ _ h => h.1)
  obtain ⟨b,hb,hb'⟩ := select_nonneg F o hq (fun _ _ h => h.1)
  let f (x) := if ∃ t, P x t then a x else 0-b x
  have hd : Fn L f := branches hp.exists ha (minus F (val L 0) hb)
  refine ⟨f,hd,?_⟩
  rintro x ⟨t,ht⟩
  by_cases h : ∃ y, P x y
  · simpa [f,h] using (ha' x h).2
  have hn : t < 0 := lt_of_not_ge fun he => h ⟨t,he,ht⟩
  have h' : ∃ y, Q x y := ⟨-t,by linarith,by simpa using ht⟩
  simpa [f,h] using (hb' x h').2

end MatrixComplexity.Tame.Regular
