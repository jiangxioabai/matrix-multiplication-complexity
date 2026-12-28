import MatrixComplexityLean.SeedCompose

/-! # Charging constants, scalar products and finite sums -/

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

theorem single (h : Step R univ P (insert f P) m n) : Can R P m n {f} :=
  ⟨_,_,_,by simp,by simp,Prep.done.step h,singleton_subset_iff.mpr (mem_insert _ _)⟩

theorem sum2 (hf : f ∈ P) (hg : g ∈ P) : Can R P 0 1 {f+g} :=
  single (.add hf hg)

theorem diff2 (hf : f ∈ P) (hg : g ∈ P) : Can R P 0 1 {f-g} :=
  single (.sub hf hg)

theorem prod2 (hf : f ∈ P) (hg : g ∈ P) : Can R P 1 1 {f*g} :=
  single (.gate .mul hf hg (fun _ _ => trivial))

theorem add (hf : Can R P m n {f}) (hg : Can R P a b {g}) :
    Can R P (m+a) (n+b+1) {f+g} :=
  (hf.pair hg).thenDo (sum2 (by simp) (by simp))

theorem sub (hf : Can R P m n {f}) (hg : Can R P a b {g}) :
    Can R P (m+a) (n+b+1) {f-g} :=
  (hf.pair hg).thenDo (diff2 (by simp) (by simp))

theorem mul (hf : Can R P m n {f}) (hg : Can R P a b {g}) :
    Can R P (m+a+1) (n+b+1) {f*g} :=
  (hf.pair hg).thenDo (prod2 (by simp) (by simp))

def Constants (P : Bank F I) := ∀ c : F, (fun _ => c) ∈ P

theorem initial : Constants (start F I) := fun c => Or.inr ⟨c,rfl⟩

theorem Constants.more (hc : Constants P) (hs : P ⊆ Q) : Constants Q :=
  fun c => hs (hc c)

theorem total (hc : Constants P) (x : J → Signal F I) (s : Finset J)
    (h : ∀ j ∈ s, Can R P m n {x j}) :
    Can R P (s.card*m) (s.card*(n+1)) {∑ j ∈ s, x j} := by
  induction s using Finset.induction_on with
  | empty => simpa using (get (hc 0) : Can R P 0 0 {0})
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi]
    apply ((h i (Finset.mem_insert_self _ _)).add
      (ih (fun _ h₁ => h _ (Finset.mem_insert_of_mem h₁)))).budget <;>
      apply le_of_eq <;> ring

theorem list [Fintype J] (hc : Constants P) (x : J → Signal F I)
    (h : ∀ j, Can R P m n {x j}) :
    Can R P (size J*m) (size J*(n+1)) {fun z => ∑ j, x j z} := by
  simpa only [Finset.card_univ,show (∑ i, x i) = (fun z => ∑ j, x j z) from funext fun _ => Finset.sum_apply _ _ _] using total hc x Finset.univ (fun j _ => h j)

theorem dot [Fintype J] (hc : Constants P) (x y : J → Signal F I)
    (hx : ∀ j, x j ∈ P) (hy : ∀ j, y j ∈ P) :
    Can R P (size J) (size J*2) {fun z => ∑ j, x j z * y j z} := by
  simpa using (list (R:=R) hc (fun j => x j * y j) fun j => prod2 (hx j) (hy j))
end Can

end Construction

end Machines

end MatrixComplexity.LimitedRandomness
