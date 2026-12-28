import MatrixComplexityLean.SeedDoubling

/-! # Turning a preparation and a list of equalities into an exact decision tree -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Construction
variable [RCLike F] {R : Rules F} {P Q B C : Bank F I} {f g : Signal F I}
  {out : (I → F) → Bill} {u₁ u₂ v₁ v₂ : ℕ}


def Checks (R : Rules F) (m n : ℕ) (P : (I → F) → Prop) :=
  ∃ out, Computes R out ∧ ∀ x, ((out x).accept=true ↔ P x) ∧
    (out x).gates ≤ m ∧ (out x).work ≤ n

theorem compareList (f g : J → Signal F I) (s : Finset J)
    (hf : ∀ j, f j ∈ P) (hg : ∀ j, g j ∈ P)
    {U : Set (I → F)} (K : Prop)
    (he : ∀ x ∈ U, (out x).gates=m ∧ (out x).work=n+s.card ∧
      ((out x).accept=true ↔ K ∧ ∀ j ∈ s, f j x=g j x)) :
    Tree R out U P m n := by
  induction s using Finset.induction_on generalizing U K n with
  | empty =>
    apply Tree.leaf (decide K)
    intro x hx
    have hh := he x hx
    cases h : out x
    simp [h] at hh
    simp [hh,decide_eq_true_eq]
    exact Bool.eq_iff_iff.mpr (by simpa using hh.2.2)
  | @insert i s hi ih =>
    have hwork (x) (hx : x ∈ U) : (out x).work=n+1+s.card := by
      rw [(he x hx).2.1,Finset.card_insert_of_notMem hi]; omega
    have hstrict (H : Set F) (hH : H ⊆ ({0}:Set F)ᶜ) :
        Tree R out (branch U (f i) (g i) H) P m (n+1) := by
      apply ih False
      intro x hx
      have hu : f i x ≠ g i x := sub_ne_zero.mp (hH hx.2)
      exact ⟨(he x hx.1).1,hwork _ hx.1,by simp [(he x hx.1).2.2,hu]⟩

    refine .compare (hf i) (hg i) (hstrict _ (by rw [← R.covers]; exact subset_union_left))
      (ih K ?_) (hstrict _ (by rw [← R.covers]; exact subset_union_right))
    intro x hx
    have hu : f i x = g i x := sub_eq_zero.mp hx.2
    exact ⟨(he x hx.1).1,hwork _ hx.1,by simp [(he x hx.1).2.2,hu]⟩

theorem Can.check [Fintype J] (f g : J → Signal F I)
    (h : Can R (start F I) m n P) (hf : ∀ j, f j ∈ P) (hg : ∀ j, g j ∈ P) :
    Checks R m (n+size J) (fun x => ∀ j, f j x=g j x) := by
  obtain ⟨B,a,b,ha,hb,hp,he⟩ := h
  let out (x : I → F) : Bill := ⟨decide (∀ j, f j x=g j x),a,b+size J⟩
  refine ⟨out,?_,fun x => ⟨by simp [out],ha,Nat.add_le_add_right hb _⟩⟩
  apply hp.emit
  exact compareList f g Finset.univ (fun i => he (hf i)) (fun i => he (hg i)) True
    (fun x _ => by simp [out,size])

theorem reject (R : Rules F) : Checks R m n (fun _ : I → F => False) :=
  ⟨fun _ => ⟨false,0,0⟩,.leaf false (fun _ _ => rfl),fun _ => ⟨by simp,Nat.zero_le _,Nat.zero_le _⟩⟩

end Construction

end Machines

end MatrixComplexity.LimitedRandomness
