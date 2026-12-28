import MatrixComplexityLean.SeedDoubling
import MatrixComplexityLean.SeedNodes

/-! # Summing equal-coefficient inputs once before binary doubling -/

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

theorem batch (x : J → Signal F I) (s : Finset J) (q : J → ℕ)
    (h : ∀ j, Can R P 0 (q j) {x j}) :
    Can R P 0 (∑ j ∈ s, q j) (⋃ i ∈ s, {x i}) := by
  induction s using Finset.induction_on with
  | empty => simpa using (given (empty_subset P) : Can R P 0 0 ∅)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simpa only [Finset.set_biUnion_insert] using (h i).pair ih

def extra (l : ℕ) := l*(2*bits l+1)

theorem grouped [Fintype J] (hc : Constants P) (x : J → Signal F I)
    (hx : ∀ j, x j ∈ P) (w : J → Fin l) :
    Can R P 0 (size J+extra l) {fun z => ∑ j, ((w j).val:F)*x j z} := by
  let s := fun r : Fin l => Finset.univ.filter (fun j => w j=r)
  let y := fun r => ∑ j ∈ s r, x j
  have hy : Can R P 0 (size J) (range y) := by
    have he : ∑ r, (s r).card = size J := by
      simpa [s] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ w
    rw [← he]
    apply (batch y Finset.univ (fun r => (s r).card) ?_).select
    · exact fun f ⟨i,hi⟩ => mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_univ _,hi.symm⟩⟩
    intro r
    simpa [y] using total (R:=R) hc x (s r) fun i _ => get (hx i)
  have ht : (fun z => ∑ j, ((w j).val:F)*x j z) =
      (fun z => ∑ r : Fin l, (r.val:F)*y r z) := by
    funext z
    rw [← Finset.sum_fiberwise Finset.univ w]
    apply Finset.sum_congr rfl
    intro r _
    simp only [y,Finset.sum_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  rw [ht]
  have hl (r : Fin l) : r.val < 2^bits l :=
    r.isLt.trans_le ((show l ≤ 2*l by omega).trans Nat.lt_log2_self.le)
  simpa [size,extra] using hy.after (weights (hc.more subset_union_left) y
    (fun r => Or.inr (mem_range_self r)) Fin.val hl)

end Can

end Construction

end Machines

end MatrixComplexity.LimitedRandomness
