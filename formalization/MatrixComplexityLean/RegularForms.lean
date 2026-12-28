import MatrixComplexityLean.TameRelations
import Mathlib.Topology.Baire.Lemmas

/-! # Quantifying over a real coordinate and pulling back definable tests -/

noncomputable section
namespace MatrixComplexity.Tame.Regular

open FirstOrder MatrixProductVerification AnalyticRank Set Filter
open scoped Topology ContDiff

variable {L : Language.{0,0}} [L.Structure ℝ] {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

abbrev Test (L : Language.{0,0}) [L.Structure ℝ] (p : Vec X → Prop) := Form L p
abbrev Fn (L : Language.{0,0}) [L.Structure ℝ] (f : Vec X → ℝ) := DefinableFun L univ f

theorem exR {p : Vec X → ℝ → Prop}
    (h : Form L (fun q : Vec (X ⊕ Unit) => p (q ∘ Sum.inl) (q (.inr ())))) :
    Form L fun x => ∃ t, p x t := by
  apply (Form.existsVec (p:=fun x y => p x (y ())) h).iff_of
  exact fun _ => ⟨fun ⟨y,hy⟩ => ⟨y (),hy⟩,fun ⟨t,ht⟩ => ⟨fun _ => t,ht⟩⟩

theorem allR {p : Vec X → ℝ → Prop}
    (h : Form L (fun q : Vec (X ⊕ Unit) => p (q ∘ Sum.inl) (q (.inr ())))) :
    Form L fun x => ∀ t, p x t := by
  apply (Form.forallVec (p:=fun x y => p x (y ())) h).iff_of
  exact fun _ => ⟨fun h t => h (fun _ => t),fun h y => h (y ())⟩

theorem val (L : Language.{0,0}) [L.Structure ℝ] (a : ℝ) :
    Fn L (fun _ : Vec X => a) := L.definableFun_const _ (mem_univ _)

theorem coord (L : Language.{0,0}) [L.Structure ℝ] (i : X) :
    Fn L (fun q : Vec X => q i) := DefinableFun.proj L

variable (F : ExpField L) {f g h : Vec X → ℝ}
include F

theorem smaller (hf : Fn L f) (hg : Fn L g) : Form L fun x => f x < g x := F.compare hf hg

theorem leq (hf : Fn L f) (hg : Fn L g) : Form L fun x => f x ≤ g x :=
  (smaller F hg hf).neg.iff_of fun _ => not_lt

theorem plus (hf : Fn L f) (hg : Fn L g) : Fn L fun x => f x + g x :=
  definable_binary_comp F.ops.add hf hg

theorem minus (hf : Fn L f) (hg : Fn L g) : Fn L fun x => f x - g x :=
  definable_binary_comp F.ops.sub hf hg

theorem times (hf : Fn L f) (hg : Fn L g) : Fn L fun x => f x * g x :=
  definable_binary_comp F.ops.mul hf hg

theorem near (hf : Fn L f) (hg : Fn L g) (hh : Fn L h) :
    Form L fun x => dist (f x) (g x) < h x := by
  apply ((smaller F (minus F (val L 0) hh) (minus F hf hg)).and
    (smaller F (minus F hf hg) hh)).iff_of
  intro x
  rw [Real.dist_eq,abs_lt,zero_sub]

theorem nearVec {u v : Vec X → Vec Y} (hu : DefinableMap L univ u)
    (hv : DefinableMap L univ v) (hh : Fn L h) :
    Form L fun x => 0 < h x ∧ dist (u x) (v x) < h x := by
  apply ((smaller F (val L 0) hh).and (Form.all (fun i => near F (hu i) (hv i) hh))).iff_of
  intro x
  exact and_congr_right fun h => (dist_pi_lt_iff h).symm

omit F in
theorem read {p : Vec Y → Prop} (hp : Form L p) (a : Y → X) :
    Form L fun x => p (x ∘ a) := hp.pull (fun i => coord L (a i))

omit F in
theorem bind {a : Vec X → Vec Y} {f : Vec Y → ℝ} (hf : Fn L f)
    (ha : DefinableMap L univ a) : Fn L fun x => f (a x) := hf.comp ha

end MatrixComplexity.Tame.Regular
