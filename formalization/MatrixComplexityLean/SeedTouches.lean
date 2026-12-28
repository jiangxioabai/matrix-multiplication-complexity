import MatrixComplexityLean.SeedLocated

/-! # Counting the first uses of raw input scalars -/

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

def uses (f : Signal F I) (J : Finset I) :=
  ∀ x y, (∀ i ∈ J, x i = y i) → f x = f y

def fixes (U : Set (I → F)) (J : Finset I) :=
  ∀ x ∈ U, ∀ y : I → F, (∀ i ∈ J, x i = y i) → y ∈ U

def Seen (P : Bank F I) (J : Finset I) :=
  ∀ f ∈ P, (∃ i, f = fun x => x i) ∨ uses f J

variable {H J : Finset I}

theorem uses.more (h : uses f J) (hs : J ⊆ H) : uses f H :=
  fun x y he => h x y (fun i hi => he i (hs hi))

theorem Seen.more (h : Seen P J) (hs : J ⊆ H) : Seen P H :=
  fun _ hf => (h _ hf).imp_right fun he => he.more hs

theorem Seen.one (h : Seen P J) (hf : f ∈ P) :
    ∃ H, J ⊆ H ∧ H.card ≤ J.card+1 ∧ uses f H := by
  rcases h _ hf with ⟨i,rfl⟩|he
  · exact ⟨insert i J,Finset.subset_insert _ _,Finset.card_insert_le _ _,
      fun _ _ hv => hv i (Finset.mem_insert_self _ _)⟩
  exact ⟨J,Finset.Subset.refl _,by omega,he⟩


theorem Seen.two (h : Seen P J) (hf : f ∈ P) (hg : g ∈ P) :
    ∃ H, J ⊆ H ∧ H.card ≤ J.card+2 ∧ uses f H ∧ uses g H := by
  obtain ⟨L,hl,hs,hf⟩ := h.one hf
  obtain ⟨D,hd,hc,hg⟩ := (h.more hl).one hg
  exact ⟨D,hl.trans hd,by omega,hf.more hd,hg⟩

theorem Seen.combine (h : Seen P J) (hf : f ∈ P) (hg : g ∈ P) (op : F → F → F) :
    ∃ H, J ⊆ H ∧ H.card ≤ J.card+2 ∧ Seen (insert (fun x => op (f x) (g x)) P) H := by
  obtain ⟨D,hd,hc,hf,hg⟩ := h.two hf hg
  refine ⟨D,hd,hc,?_⟩
  rintro u (rfl|hu)
  · exact Or.inr fun x y he => congrArg₂ op (hf x y he) (hg x y he)
  exact h.more hd u hu

theorem Step.touch (h : Step R U P Q m n) (he : R.free=false) (hs : Seen P J) :
    ∃ H, J ⊆ H ∧ H.card ≤ J.card+2*n ∧ Seen Q H := by
  cases h with
  | add hf hg => exact hs.combine hf hg (· + ·)
  | sub hf hg => exact hs.combine hf hg (· - ·)
  | gate op hf hg _ => exact hs.combine hf hg (fun x y => op.act R.ops x y)
  | plus h _ _ | scale _ h _ => simp [he] at h

theorem History.touch (h : History R U P m n) (he : R.free=false) :
    ∃ H : Finset I, H.card ≤ 2*n ∧ Seen P H ∧ fixes U H := by
  induction h with
  | empty =>
    refine ⟨∅,by simp,?_,fun _ _ _ _ => mem_univ _⟩
    rintro f (hf|⟨c,rfl⟩)
    · exact Or.inl hf
    exact Or.inr fun _ _ _ => rfl
  | step h st ih =>
    obtain ⟨J,hj,hs,hv⟩ := ih
    obtain ⟨H,hh,hc,hd⟩ := st.touch he hs
    exact ⟨H,by omega,hd,fun x hx y hy => hv _ hx _ (fun i hi => hy i (hh hi))⟩
  | test h hf hg _ ih =>
    obtain ⟨J,hj,hs,hv⟩ := ih
    obtain ⟨H,hh,hc,hf,hg⟩ := hs.two hf hg
    refine ⟨H,by omega,hs.more hh,fun x hx y hy => ⟨hv _ hx.1 _ (fun i hi => hy i (hh hi)),?_⟩⟩
    rw [← hf _ _ hy,← hg _ _ hy] <;> exact hx.2

end Machines

end MatrixComplexity.LimitedRandomness
