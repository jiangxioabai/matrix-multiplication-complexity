import MatrixComplexityLean.RegularColor

/-! # Definable neighborhoods, closures and points of continuity -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

variable (F : ExpField L)
include F

theorem local_form {p : Vec X → Vec Y → Prop} {u : Vec X → Vec Y}
    (hu : DefinableMap L univ u)
    (hp : Form L fun q : Vec (X ⊕ Y) => p (q ∘ Sum.inl) (q ∘ Sum.inr)) :
    Form L fun x => ∀ᶠ y in 𝓝 (u x), p x y := by
  let P (x : Vec X) := ∃ d : ℝ, 0 < d ∧ ∀ y : Vec Y, 0 < d ∧ dist y (u x) < d → p x y
  have hd : Form L P := by
    apply exR
    apply Form.and
    · exact smaller F (val L 0) (coord L (X:=X ⊕ Unit) (.inr ()))
    apply Form.forallVec
    let G := (X ⊕ Unit) ⊕ Y
    let a : Vec G → Vec X := fun q i => q (.inl (.inl i))
    let b : Vec G → Vec Y := fun q => q ∘ Sum.inr
    have ha : DefinableMap L univ a := fun i => coord L _
    have hb : DefinableMap L univ b := fun i => coord L _
    apply Form.imp
    · exact nearVec F hb (u:=b) (v:=fun q => u (a q))
        (fun j => bind (hu j) ha) (coord L (X:=G) (.inl (.inr ())))
    exact read hp (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)
  apply hd.iff_of
  intro x
  constructor
  · rintro ⟨d,hd,h⟩
    exact Filter.mem_of_superset (Metric.ball_mem_nhds (u x) hd) fun y hy => h y ⟨hd,hy⟩
  · intro h
    obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp h
    exact ⟨d,hd,fun y hy => hs hy.2⟩

theorem inner {p : Vec X → Prop} (hp : Form L p) :
    Form L fun x => x ∈ interior {y | p y} := by
  exact (local_form F (u:=id) (p:=fun _ y => p y) (fun i => coord L i)
    (read hp Sum.inr)).iff_of fun x => mem_interior_iff_mem_nhds.symm

theorem closed {p : Vec X → Prop} (hp : Form L p) :
    Form L fun x => x ∈ closure {y | p y} := by
  apply (inner F hp.neg).neg.iff_of
  intro x
  change x ∈ (interior {y | p y}ᶜ)ᶜ ↔ _
  rw [← closure_eq_compl_interior_compl]

theorem small_variation {f : Vec X → ℝ} (hf : Fn L f) {u : Vec Y → Vec X} {t : Vec Y → ℝ}
    (hu : DefinableMap L univ u) (ht : Fn L t) :
    Form L fun x => ∀ᶠ y in 𝓝 (u x), dist (f y) (f (u x)) < t x := by
  apply local_form F hu
  let a : Vec (Y ⊕ X) → Vec Y := fun q => q ∘ Sum.inl
  let b : Vec (Y ⊕ X) → Vec X := fun q => q ∘ Sum.inr
  have ha : DefinableMap L univ a := fun i => coord L _
  have hb : DefinableMap L univ b := fun i => coord L _
  exact near F (bind hf hb) (bind (a:=a) (bind (a:=u) hf hu) ha) (bind ht ha)

theorem continuous_form {f : Vec X → ℝ} (hf : Fn L f) : Form L fun x => ContinuousAt f x := by
  simp_rw [ContinuousAt,Metric.tendsto_nhds]
  apply allR
  let a : Vec (X ⊕ Unit) → Vec X := fun q => q ∘ Sum.inl
  have ha : DefinableMap L univ a := fun i => coord L _
  have he := coord L (X:=X ⊕ Unit) (.inr ())
  exact (smaller F (val L 0) he).imp (small_variation F hf ha he)

end MatrixComplexity.Tame.Regular
