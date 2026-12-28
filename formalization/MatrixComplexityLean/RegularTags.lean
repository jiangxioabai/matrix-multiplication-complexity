import MatrixComplexityLean.RegularVector

/-! # Definable choice of a witness and its finite tag -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem tagged_choice (F : ExpField L) (o : OMinimal L)
    (R : Y → Vec X → Vec Z → Prop)
    (hr : ∀ i, Form L fun q : Vec (X ⊕ Z) => R i (q ∘ Sum.inl) (q ∘ Sum.inr)) :
    ∃ g : Vec X → Vec (Y ⊕ Z), DefinableMap L univ g ∧
      (∀ x i, g x (.inl i) = 0 ∨ g x (.inl i) = 1) ∧
      (∀ x i, g x (.inl i) = 1 → R i x (g x ∘ Sum.inr)) ∧
      ∀ x, (∃ i y, R i x y) → ∃ i, g x (.inl i) = 1 := by
  classical
  let P (x : Vec X) (y : Vec (Y ⊕ Z)) :=
    ∃ i, R i x (y ∘ Sum.inr) ∧ ∀ j, y (.inl j) = if i=j then 1 else 0
  let A := X ⊕ (Y ⊕ Z)
  have hp : Form L fun q : Vec A => P (q ∘ Sum.inl) (q ∘ Sum.inr) := by
    apply Form.any
    intro i
    apply Form.and
    · exact read (hr i) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
    apply Form.all
    intro j
    exact Form.eq (coord L (X:=A) (.inr (.inl j))) (val L _)
  obtain ⟨g,hg,he⟩ := select_vector F o (R:=P) hp
  let Q (x : Vec X) := ∃ y, P x y
  have hq : Form L Q := Form.existsVec hp
  let w (x : Vec X) (j : Y ⊕ Z) := if Q x then g x j else 0
  have hw : DefinableMap L univ w := fun j => branches hq (hg j) (val L 0)
  refine ⟨w,hw,?_,?_,?_⟩
  · intro x i
    by_cases h : Q x
    · obtain ⟨j,hj,h⟩ := he x h
      have he' : w x (.inl i) = if j=i then 1 else 0 := by
        simp only [w,if_pos (show Q x from ⟨g x,j,hj,h⟩),h i]
      rw [he']
      split <;> simp
    exact Or.inl (if_neg h)
  · intro x i hi
    have hx : Q x := by
      by_contra h
      simp [w,h] at hi
    obtain ⟨j,hj,h⟩ := he x hx
    have hji : j=i := by
      by_contra hn
      simp [w,hx,h i,hn] at hi
    subst j
    have hw' : w x = g x := funext fun j => if_pos hx
    rw [hw']
    exact hj
  · rintro x ⟨i,y,hi⟩
    have hx : Q x := ⟨Sum.elim (fun j => if i=j then 1 else 0) y,i,hi,fun _ => rfl⟩
    obtain ⟨j,_,h⟩ := he x hx
    exact ⟨j,by simp [w,hx,h j]⟩

end MatrixComplexity.Tame.Regular
