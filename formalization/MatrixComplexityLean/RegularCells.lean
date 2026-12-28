import MatrixComplexityLean.RegularVector
import MatrixComplexityLean.RegularNull

/-! # Choice and dimension consequences for the two cache lower bounds -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem smooth_section (F : ExpField L) (o : OMinimal L) (R : Vec X → Vec Y → Prop)
    (hr : Form L (fun q : Vec (X ⊕ Y) => R (q ∘ Sum.inl) (q ∘ Sum.inr)))
    (hn : (interior {x | ∃ y, R x y}).Nonempty) :
    ∃ (V : Set (Vec X)) (g : Vec X → Vec Y), IsOpen V ∧ V.Nonempty ∧
      ∀ x ∈ V, R x (g x) ∧ DifferentiableAt ℝ g x := by
  classical
  obtain ⟨g,hg,he⟩ := select_vector F o hr
  obtain ⟨V,hv,hm,hs,hd⟩ := smooth_generic F o hg _ isOpen_interior hn
  exact ⟨V,g,hv,hm,fun x hx => ⟨he x (interior_subset (s := {x | ∃ y, R x y}) (hs hx)),
    (smooth_at (hd _ hx)).differentiableAt (by simp)⟩⟩

theorem cells (F : ExpField L) (o : OMinimal L) : Cells L where
  closure_def _ := closure_def F
  small _ := null_closure F o
  section_on_open := smooth_section F o

theorem choice_and_dimension : DefinableChoiceAndDimension := fun _ _ F o => cells F o

end MatrixComplexity.Tame.Regular
