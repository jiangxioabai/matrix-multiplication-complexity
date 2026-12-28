import MatrixComplexityLean.SeedWiring

/-! # Serial and parallel composition of preparations -/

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


namespace Can
theorem given (h : Q ⊆ P) : Can R P 0 0 Q := ⟨P,0,0,le_rfl,le_rfl,.done,h⟩

theorem get (h : f ∈ P) : Can R P 0 0 {f} := given (singleton_subset_iff.mpr h)

theorem budget (h : Can R P m n Q) (hm : m ≤ a) (hn : n ≤ b) : Can R P a b Q := by
  obtain ⟨L,_,_,ha,hb,hp,he⟩ := h
  exact ⟨L,_,_,ha.trans hm,hb.trans hn,hp,he⟩

theorem select (h : Can R P m n Q) (hs : B ⊆ Q) : Can R P m n B := by
  obtain ⟨L,_,_,ha,hb,hp,he⟩ := h
  exact ⟨L,_,_,ha,hb,hp,hs.trans he⟩

theorem more (h : Can R P m n Q) (hs : P ⊆ B) : Can R B m n Q := by
  obtain ⟨L,_,_,ha,hb,hp,he⟩ := h
  obtain ⟨C,hc,hq⟩ := hp.more hs
  exact ⟨C,_,_,ha,hb,hq,he.trans hc⟩

theorem keep (h : Can R P m n Q) : Can R P m n (P ∪ Q) := by
  obtain ⟨L,_,_,ha,hb,hp,he⟩ := h
  exact ⟨L,_,_,ha,hb,hp,union_subset hp.sub he⟩

theorem thenDo (h : Can R P m n Q) (g : Can R Q a b C) :
    Can R P (m+a) (n+b) C := by
  obtain ⟨L,_,_,ha,hb,hp,he⟩ := h
  obtain ⟨D,_,_,hc,hd,hq,hf⟩ := g.more he
  exact ⟨D,_,_,Nat.add_le_add ha hc,Nat.add_le_add hb hd,hp.join hq,hf⟩

theorem after (h : Can R P m n Q) (g : Can R (P ∪ Q) a b C) :
    Can R P (m+a) (n+b) C := h.keep.thenDo g

theorem pair (h : Can R P m n Q) (g : Can R P a b C) :
    Can R P (m+a) (n+b) (Q ∪ C) :=
  h.after ((g.more subset_union_left).keep.select
    (union_subset_union subset_union_right Subset.rfl))

theorem many (X : J → Bank F I) (s : Finset J) (h : ∀ j ∈ s, Can R P m n (X j)) :
    Can R P (s.card*m) (s.card*n) (⋃ i ∈ s, X i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (given (empty_subset P) : Can R P 0 0 ∅)
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.add_mul,Nat.add_mul,one_mul,one_mul,
      Nat.add_comm _ m,Nat.add_comm _ n]
    simpa only [Finset.set_biUnion_insert] using
      (h i (Finset.mem_insert_self i s)).pair (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem array [Fintype J] (x : J → Signal F I) (h : ∀ j, Can R P m n {x j}) :
    Can R P (size J*m) (size J*n) (range x) := by
  have he := many (fun j => {x j}) Finset.univ (fun j _ => h j)
  simp only [Finset.card_univ] at he
  exact he.select fun f ⟨j,hj⟩ => mem_iUnion.mpr
    ⟨j,mem_iUnion.mpr ⟨Finset.mem_univ _,hj.symm⟩⟩
end Can

end Construction

end Machines

end MatrixComplexity.LimitedRandomness
