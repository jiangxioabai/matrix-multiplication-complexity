import MatrixComplexityLean.RegularSmooth
import Mathlib.Data.Finset.Sort

/-! # Finite real fibers and their increasing enumerations -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

abbrev Window := {q : ℚ × ℚ // q.1 < q.2}

def band (q : Window) := Ioo (q.val.1:ℝ) (q.val.2:ℝ)

theorem band_nonempty (q : Window) : (band q).Nonempty :=
  Set.nonempty_Ioo.mpr (by exact_mod_cast q.property)

theorem finite_or_band (o : OMinimal L) {S : Set ℝ}
    (hd : Form L fun q : Vec Unit => q () ∈ S) :
    S.Finite ∨ ∃ q, band q ⊆ S := by
  obtain ⟨pieces,hp,he⟩ := o S hd
  by_cases h : ∀ P ∈ pieces, Set.Subsingleton P
  · left
    apply (pieces.finite_toSet.biUnion fun P hP => (h P hP).finite).subset
    intro t ht
    obtain ⟨P,hP,ht'⟩ := (he t).mp ht
    exact mem_iUnion₂.mpr ⟨P,hP,ht'⟩
  right
  push Not at h
  obtain ⟨P,hP,h⟩ := h
  have ha : ∃ a ∈ P, ∃ b ∈ P, a < b := by
    by_contra! hn
    obtain ⟨x,hx,y,hy,hxy⟩ := h
    exact hxy (le_antisymm (hn _ hy _ hx) (hn _ hx _ hy))
  obtain ⟨a,ha,b,hb,hab⟩ := ha
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn hab
  obtain ⟨d,hd,hd'⟩ := exists_rat_btwn hc'
  refine ⟨⟨(c,d),by exact_mod_cast hd⟩,fun t ht => (he t).mpr ⟨P,hP,?_⟩⟩
  exact (hp _ hP).out ha hb ⟨hc.le.trans ht.1.le,ht.2.le.trans hd'.le⟩

def Fiber (L : Language.{0,0}) [L.Structure ℝ] (R : Vec X → ℝ → Prop) :=
  Form L fun z : Vec (X ⊕ Unit) => R (z ∘ Sum.inl) (z (.inr ()))

variable {R : Vec X → ℝ → Prop}

theorem Fiber.atPoint (hr : Fiber L R) (x : Vec X) :
    Form L fun q : Vec Unit => R x (q ()) := by
  apply Form.pull (p:=fun q : Vec (X ⊕ Unit) => R (q ∘ Sum.inl) (q (.inr ()))) hr
    (x:=fun q => Sum.elim x q)
  rintro (i|i)
  · exact val L _
  · exact coord L _

theorem Fiber.covers (F : ExpField L) (hr : Fiber L R) (q : Window) :
    Form L fun x => ∀ t ∈ band q, R x t := by
  apply allR
  have ht := coord L (X:=X ⊕ Unit) (.inr ())
  exact ((smaller F (val L (q.val.1:ℝ)) ht).and
    (smaller F ht (val L (q.val.2:ℝ)))).imp hr

def Enum (R : Vec X → ℝ → Prop) (n : ℕ) (x : Vec X) (y : Vec (Fin n)) : Prop :=
  StrictMono y ∧ ∀ t, R x t ↔ ∃ i, y i = t

theorem enum_unique {n : ℕ} {x : Vec X} {y z : Vec (Fin n)}
    (hy : Enum R n x y) (hz : Enum R n x z) : y = z :=
  (hy.1.range_inj_of_wellFoundedLT hz.1).mp
    (Set.ext fun t => (hy.2 t).symm.trans (hz.2 t))

theorem enum_exists {x : Vec X} (h : {t | R x t}.Finite) :
    ∃ n, ∃ y, Enum R n x y := by
  let s := h.toFinset
  refine ⟨s.card,s.orderEmbOfFin rfl,(s.orderEmbOfFin rfl).strictMono,fun t => ?_⟩
  change R x t ↔ t ∈ Set.range (s.orderEmbOfFin rfl)
  rw [Finset.range_orderEmbOfFin]
  exact (h.mem_toFinset).symm

theorem Fiber.enums (F : ExpField L) (hr : Fiber L R) (n : ℕ) :
    Form L fun q : Vec (X ⊕ Fin n) => Enum R n (q ∘ Sum.inl) (q ∘ Sum.inr) := by
  let A := X ⊕ Fin n
  have hs : Form L fun q : Vec A => ∀ i j : Fin n, i < j → q (.inr i) < q (.inr j) :=
    Form.all fun i => Form.all fun j => (Form.const L (i<j)).imp
      (smaller F (coord L (X:=A) (.inr i)) (coord L (X:=A) (.inr j)))
  apply Form.and
  · exact hs.iff_of fun _ => ⟨fun h _ _ hij => h _ _ hij,fun h _ _ hij => h hij⟩
  apply allR
  have h1 : Form L fun q : Vec (A ⊕ Unit) => R (fun i => q (.inl (.inl i))) (q (.inr ())) :=
    read (p:=fun q : Vec (X ⊕ Unit) => R (q ∘ Sum.inl) (q (.inr ()))) hr
      (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)
  have h2 : Form L fun q : Vec (A ⊕ Unit) => ∃ i : Fin n, q (.inl (.inr i)) = q (.inr ()) :=
    Form.any fun i => Form.eq (coord L (X:=A ⊕ Unit) (.inl (.inr i))) (coord L (X:=A ⊕ Unit) (.inr ()))
  exact ((h1.imp h2).and (h2.imp h1)).iff_of fun _ => iff_def.symm

end MatrixComplexity.Tame.Regular
