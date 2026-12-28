import MatrixComplexityLean.VerificationTameSigns
import MatrixComplexityLean.CircuitShapes
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Definable real relations, projections, and smooth sections -/

noncomputable section

namespace MatrixComplexity.Tame

open FirstOrder MatrixProductVerification AnalyticRank ReverseCompiler Set MeasureTheory

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type}

abbrev Vec (X : Type) := X → ℝ

def Form (L : Language.{0,0}) [L.Structure ℝ] (p : Vec X → Prop) : Prop :=
  Definable univ L {x | p x}

variable {p q : Vec X → Prop}

theorem Form.and (hp : Form L p) (hq : Form L q) : Form L fun x => p x ∧ q x :=
  Definable.inter hp hq

theorem Form.or (hp : Form L p) (hq : Form L q) : Form L fun x => p x ∨ q x :=
  Definable.union hp hq

theorem Form.neg (hp : Form L p) : Form L fun x => ¬ p x := Definable.compl hp

theorem Form.iff_of (hp : Form L p) (h : ∀ x, p x ↔ q x) : Form L q :=
  (show p = q from funext fun x => propext (h x)) ▸ hp

theorem Form.imp (hp : Form L p) (hq : Form L q) : Form L fun x => p x → q x :=
  (hp.neg.or hq).iff_of fun _ => by tauto

theorem Form.const (L : Language.{0,0}) [L.Structure ℝ] (a : Prop) : Form L fun _ : Vec X => a := by
  by_cases h : a
  · simp [Form,h,definable_univ]
  · simp [Form,h,definable_empty]

theorem Form.all [Finite Y] {p : Y → Vec X → Prop} (h : ∀ y, Form L (p y)) :
    Form L fun x => ∀ y, p y x := by
  unfold Form
  rw [show {x | ∀ y, p y x} = ⋂ y, {x | p y x} by ext; simp]
  exact definable_iInter_of_finite h

theorem Form.any [Finite Y] {p : Y → Vec X → Prop} (h : ∀ y, Form L (p y)) :
    Form L fun x => ∃ y, p y x := by
  unfold Form
  rw [show {x | ∃ y, p y x} = ⋃ y, {x | p y x} by ext; simp]
  exact definable_iUnion_of_finite h

theorem Form.forallVec [Finite Y] {p : Vec X → Vec Y → Prop}
    (h : Form L fun z : Vec (X ⊕ Y) => p (z ∘ Sum.inl) (z ∘ Sum.inr)) :
    Form L fun x => ∀ y, p x y := Definable.forall_of_finite h

theorem Form.existsVec [Finite Y] {p : Vec X → Vec Y → Prop}
    (h : Form L fun z : Vec (X ⊕ Y) => p (z ∘ Sum.inl) (z ∘ Sum.inr)) :
    Form L fun x => ∃ y, p x y := Definable.exists_of_finite h

theorem Form.pull [Finite X] (hp : Form L p) {x : Vec Y → Vec X} (hx : DefinableMap L univ x) :
    Form L fun t => p (x t) := Definable.preimage_map hx hp

theorem Form.eq {f g : Vec X → ℝ} (hf : DefinableFun L univ f) (hg : DefinableFun L univ g) :
    Form L fun x => f x = g x := hf.ofPred_eq hg

theorem Form.ne {f g : Vec X → ℝ} (hf : DefinableFun L univ f) (hg : DefinableFun L univ g) :
    Form L fun x => f x ≠ g x := (Form.eq hf hg).neg

theorem dexp (F : ExpField L) {f : Vec X → ℝ} (hf : DefinableFun L univ f) :
    DefinableFun L univ fun x => Real.exp (f x) :=
  F.exp.comp (g:=fun x _ => f x) (fun _ => hf)

theorem source_def (F : ExpField L) {n : ℕ} (P : Source Y n)
    {x : Vec X → Vec Y} (hx : DefinableMap L univ x) (i : Fin n) :
    DefinableFun L univ (fun z => P.toProgram.eval (x z) i) := by
  apply P.toProgram.definable_eval_with_exp F.ops F.exp x hx
  clear i
  induction P with
  | empty => trivial
  | push p g ih =>
    refine ⟨ih,?_⟩
    cases g <;> simp [Instruction.toGate]

theorem source_regular (F : ExpField L) {n : ℕ} (P : Source Y n)
    {x : Vec X → Vec Y} (hx : DefinableMap L univ x) :
    Form L fun z => P.toProgram.StandardRegularAt (x z) := by
  induction P with
  | empty => exact Form.const _ True
  | push p g ih =>
    apply ih.and
    cases g <;> simp only [Instruction.toGate]
    case div a b =>
      exact (Form.const _ _).or ((Form.const _ _).and
        (Form.ne (source_def F p hx b) (L.definableFun_const _ (mem_univ _))))
    case log a =>
      exact (Form.const _ _).or ((Form.const _ _).and
        (F.compare (L.definableFun_const _ (mem_univ _)) (source_def F p hx a)))
    case mul a b =>
      exact (Form.const _ _).or ((Form.const _ _).and
        (Form.ne (source_def F p hx b) (L.definableFun_const _ (mem_univ _))))
    case exp a =>
      exact (Form.const _ _).or ((Form.const _ _).and
        (F.compare (L.definableFun_const _ (mem_univ _)) (source_def F p hx a)))
    all_goals exact Form.const _ True

/-- The dimension theorem and definable choice with piecewise C¹
regularity, in the form needed on a nonempty open base. These are
independent consequences of o-minimal cell decomposition. -/
structure Cells (L : Language.{0,0}) [L.Structure ℝ] : Prop where
  closure_def : ∀ {I : Type} [Fintype I] (S : Set (Vec I)),
    Definable univ L S → Definable univ L (closure S)
  small : ∀ {I : Type} [Fintype I] (S : Set (Vec I)),
    Definable univ L S → interior S = ∅ → volume (closure S) = 0
  section_on_open : ∀ {I J : Type} [Fintype I] [Fintype J] (R : Vec I → Vec J → Prop),
    Form L (fun z : Vec (I ⊕ J) => R (z ∘ Sum.inl) (z ∘ Sum.inr)) →
    (interior {x | ∃ y, R x y}).Nonempty →
    ∃ (V : Set (Vec I)) (g : Vec I → Vec J), IsOpen V ∧ V.Nonempty ∧
      ∀ x ∈ V, R x (g x) ∧ DifferentiableAt ℝ g x

def DefinableChoiceAndDimension : Prop :=
  ∀ (L : Language.{0,0}) [L.Structure ℝ], ExpField L → OMinimal L → Cells L

theorem Cells.null_if_no_section (cell : Cells L) [Fintype X] [Fintype Y]
    {R : Vec X → Vec Y → Prop}
    (h : Form L (fun z : Vec (X ⊕ Y) => R (z ∘ Sum.inl) (z ∘ Sum.inr)))
    (obstruction : ∀ (V : Set (Vec X)) (g : Vec X → Vec Y), IsOpen V → V.Nonempty →
      (∀ x ∈ V, R x (g x) ∧ DifferentiableAt ℝ g x) → False) :
    volume {x | ∃ y, R x y} = 0 := by
  refine measure_mono_null subset_closure (cell.small _ (Form.existsVec h) ?_)
  by_contra hh
  obtain ⟨V,g,ho,hv,hg⟩ := cell.section_on_open R h (nonempty_iff_ne_empty.mpr hh)
  exact obstruction V g ho hv hg

end MatrixComplexity.Tame
