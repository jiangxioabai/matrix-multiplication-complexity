import MatrixComplexityLean.SeedAppend

/-! # Frozen paths and affine representatives of their registers -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

variable [RCLike F] {R : Rules F} {U V : Set (I → F)} {P Q : Bank F I}
  {f g : Signal F I} {out : (I → F) → Bill}
variable [Fintype I]
open Straight
local notation "ι" => RingHom.id F
variable {T : Type} [Fintype T] (S : Straight F I T m)

/-- On the whole path the equations hold. Near any point of the path
their vanishing also suffices to stay on it. No rank condition is imposed. -/
structure Frozen (o : Alphabet F) (S : Straight F I T m) (U : Set (I → F)) : Prop where
  valid : ∀ x ∈ U, S.valid ι o x
  holds : ∀ x ∈ U, S.res ι o x=0
  localize : ∀ x ∈ U, ∀ᶠ z in 𝓝 x, S.res ι o z=0 → z ∈ U

def View (o : Alphabet F) (S : Straight F I T m) (f : Signal F I) :=
  ∃ r : Row F (Reg I m), ∀ x, r.app ι (S.run ι o x) = f x

structure Frame (o : Alphabet F) (S : Straight F I T m)
    (U : Set (I → F)) (P : Bank F I) : Prop extends Frozen o S U where
  regs : ∀ f ∈ P, View o S f

variable {S} {o : Alphabet F}

def emptyPath (F I : Type) [Field F] : Straight F I (Fin 0) 0 :=
  ⟨Fin.elim0,fun i => Fin.elim0 i,Fin.elim0⟩

theorem begin_frame (o : Alphabet F) :
    Frame o (emptyPath F I) univ (start F I) := by
  constructor
  · exact ⟨fun _ _ i => Fin.elim0 i,fun _ _ => funext fun i => Fin.elim0 i,
      fun _ _ => Eventually.of_forall fun _ _ => mem_univ _⟩
  rintro f (⟨i,rfl⟩|⟨c,rfl⟩)
  · exact ⟨signalRow (.inl i),fun x => by rw [signalRow_app]; rfl⟩
  exact ⟨constRow c,fun x => constRow_app _ _⟩

theorem Frame.append (h : Frame o S U P) (hf : View o S f) :
    Frame o S U (insert f P) := by
  refine ⟨h.toFrozen,?_⟩
  rintro g (rfl|hg)
  · exact hf
  exact h.regs _ hg

theorem View.add (hf : View o S f) (hg : View o S g) : View o S (f+g) := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  exact ⟨plus r s,fun x => by rw [plus_app,hr,hs]; rfl⟩

theorem View.sub (hf : View o S f) (hg : View o S g) : View o S (f-g) := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := hg
  exact ⟨minus r s,fun x => by rw [minus_app,hr,hs]; rfl⟩

theorem View.scale (hf : View o S f) (c : F) : View o S (c • f) := by
  obtain ⟨r,hr⟩ := hf
  exact ⟨times c r,fun x => by rw [times_app,hr]; rfl⟩

theorem View.smooth (hf : View o S f) (hs : Smooth o) {x : I → F} (hx : S.valid ι o x) :
    AnalyticAt F f x := by
  obtain ⟨r,hr⟩ := hf
  rw [← funext hr]
  exact r.analytic fun i _ => hx.analytic hs i

theorem Frame.open_test (h : Frame o S U P) (hs : Smooth o)
    (hf : f ∈ P) (hg : g ∈ P) {H : Set F} (ho : IsOpen H) :
    Frame o S (branch U f g H) P := by
  refine ⟨⟨fun x hx => h.valid x hx.1, fun x hx => h.holds x hx.1,?_⟩,h.regs⟩
  intro x hx
  have hc := ((h.regs f hf).sub (h.regs g hg)).smooth hs (h.valid x hx.1)
  filter_upwards [h.localize x hx.1,hc.continuousAt.eventually (ho.eventually_mem hx.2)]
    with z hz he hh
  exact ⟨hz hh,he⟩

end Machines

end MatrixComplexity.LimitedRandomness
