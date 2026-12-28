import MatrixComplexityLean.RegularSelection

/-! # Definable choice with an arbitrary finite set of output coordinates -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

variable {R : Vec X → Vec Y → Prop}

theorem select_vector (F : ExpField L) (o : OMinimal L)
    (hr : Form L fun q : Vec (X ⊕ Y) => R (q ∘ Sum.inl) (q ∘ Sum.inr)) :
    ∃ f : Vec X → Vec Y, DefinableMap L univ f ∧ ∀ x, (∃ y, R x y) → R x (f x) := by
  classical
  have h (s : Finset Y) :
      ∃ f : Vec X → Vec Y, DefinableMap L univ f ∧
        ∀ x, (∃ y, R x y) → ∃ y, R x y ∧ ∀ j ∈ s, y j = f x j := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ _ => 0,fun j => val L 0,?_⟩
      rintro x ⟨y,hy⟩
      exact ⟨y,hy,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨g,hg,hh⟩ := ih
      let P (x) (t) := ∃ y, R x y ∧ y i = t ∧ ∀ j ∈ s, y j = g x j
      have hp : Fiber L P := by
        let A := (X ⊕ Unit) ⊕ Y
        let a : Vec A → Vec X := fun q j => q (.inl (.inl j))
        let b : Vec A → Vec Y := fun q => q ∘ Sum.inr
        have ha : DefinableMap L univ a := fun j => coord L _
        have ht : Form L fun q : Vec A => ∀ j ∈ s, b q j = g (a q) j :=
          Form.all fun j => (Form.const L (j ∈ s)).imp
            (Form.eq (coord L (X:=A) (.inr j)) (bind (a:=a) (hg j) ha))
        have hd : Form L fun q : Vec A => R (a q) (b q) :=
          read hr (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)
        apply Form.existsVec
        exact hd.and ((Form.eq (coord L (X:=A) (.inr i))
          (coord L (X:=A) (.inl (.inr ())))).and ht)
      obtain ⟨w,hw,he⟩ := select_real F o hp
      let f (x) := Function.update (g x) i (w x)
      have hf : DefinableMap L univ f := by
        intro j
        by_cases hj : j=i
        · subst j
          simpa only [f,Function.update_self] using! hw
        simpa only [f,Function.update_of_ne hj] using! hg j
      refine ⟨f,hf,fun x hx => ?_⟩
      obtain ⟨z,hz,hm⟩ := hh x hx
      obtain ⟨y,hy,hyi,hys⟩ := he x ⟨z i,z,hz,rfl,hm⟩
      refine ⟨y,hy,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simpa [f] using hyi
      have hn : j ≠ i := by rintro rfl; contradiction
      simpa [f,hn] using hys j hj
  obtain ⟨f,hf,h⟩ := h Finset.univ
  refine ⟨f,hf,fun x hx => ?_⟩
  obtain ⟨y,hy,hs⟩ := h x hx
  rwa [← show y = f x from funext fun i => hs i (Finset.mem_univ i)]

end MatrixComplexity.Tame.Regular
