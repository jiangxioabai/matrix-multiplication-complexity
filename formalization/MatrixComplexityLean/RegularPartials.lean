import MatrixComplexityLean.RegularMonotone

/-! # Definable first and second partial derivative conditions -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

variable [DecidableEq X] {f : Vec X → ℝ} {x : Vec X}

def axis (f : Vec X → ℝ) (i : X) (x : Vec X) (t : ℝ) :=
  f (Function.update x i t)

def coef (f : Vec X → ℝ) (i : X) (x : Vec X) :=
  deriv (axis f i x) (x i)

def HasPartial (f : Vec X → ℝ) (i : X) (x : Vec X) :=
  HasDerivAt (axis f i x) (coef f i x) (x i)

def First (f : Vec X → ℝ) (x : Vec X) :=
  ∀ i, HasPartial f i x ∧ ContinuousAt (coef f i) x

def Second (f : Vec X → ℝ) (x : Vec X) := First f x ∧ ∀ i, First (coef f i) x

theorem axis_def (hf : Fn L f) (i : X) (x : Vec X) : ScalarDef L (axis f i x) := by
  apply bind (a:=fun q : Vec Unit => Function.update x i (q ())) hf
  intro j
  by_cases h : j=i
  · subst j
    simp only [Function.update_self]
    exact coord L ()
  · simp only [Function.update_of_ne h]
    exact val L _

theorem coef_def (F : ExpField L) (hf : Fn L f) (i : X) : Fn L (coef f i) :=
  definable_coordinateDeriv F.ops F.lt hf i

theorem partial_def (F : ExpField L) (hf : Fn L f) (i : X) :
    Form L (HasPartial f i) := by
  let u : Vec X → Vec (Option X) := fun x j => Option.elim j (coef f i x) x
  have hu : DefinableMap L univ u := by
    rintro (_|j)
    · exact coef_def F hf i
    · exact coord L j
  exact Definable.preimage_map hu (definable_hasCoordinateDerivAt F.ops F.lt hf i)

theorem update_continuous (x : Vec X) (i : X) :
    Continuous (fun t : ℝ => Function.update x i t) := by
  apply continuous_pi
  intro j
  by_cases he : j=i
  · subst j
    simpa using! (continuous_id : Continuous (id : ℝ → ℝ))
  · simp only [Function.update_of_ne he]
    exact continuous_const

theorem partial_generic (F : ExpField L) (o : OMinimal L) (hf : Fn L f) (i : X) :
    Generic (HasPartial f i) := by
  apply generic_of_dense (homogeneous F o X) (partial_def F hf i)
  intro U ho hn
  obtain ⟨a,ha⟩ := hn
  have hne : ((fun t : ℝ => Function.update a i t) ⁻¹' U).Nonempty :=
    ⟨a i,by simpa using ha⟩
  obtain ⟨t,ht,hd⟩ := scalar_point F o (axis_def hf i a)
    (ho.preimage (update_continuous a i)) hne
  refine ⟨_,ht,?_⟩
  have he : axis f i (Function.update a i t) = axis f i a := by
    funext s
    simp [axis]
  change HasPartial f i (Function.update a i t)
  unfold HasPartial coef
  rw [he,Function.update_self]
  exact hd.hasDerivAt

theorem first_def (F : ExpField L) (hf : Fn L f) : Form L (First f) :=
  Form.all (fun i => (partial_def F hf i).and (continuous_form F (coef_def F hf i)))

theorem first_generic (F : ExpField L) (o : OMinimal L) (hf : Fn L f) : Generic (First f) :=
  Generic.all fun i => (partial_generic F o hf i).and (generic_cont F o (coef_def F hf i))

theorem second_def (F : ExpField L) (hf : Fn L f) : Form L (Second f) :=
  (first_def F hf).and (Form.all (fun i => first_def F (coef_def F hf i)))

theorem second_generic (F : ExpField L) (o : OMinimal L) (hf : Fn L f) : Generic (Second f) :=
  (first_generic F o hf).and (Generic.all fun i => first_generic F o (coef_def F hf i))

end MatrixComplexity.Tame.Regular
