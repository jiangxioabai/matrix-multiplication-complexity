import MatrixComplexityLean.SeedPriceGroups

/-! # The number of coordinates in large components -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Accounting
open Deck Geometry
variable {C H : Finset (Finset I)} {s t : Finset I}
  {U : Set (I → ℝ)} {P Q : Bank ℝ I} {f g : Signal ℝ I}

def covered (d : ℕ) (C : Finset (Finset I)) :=
  (C.filter fun s => 2*d < s.card).biUnion id

theorem small {i : I} (h : i ∉ covered d C) (hs : s ∈ C) (hi : i ∈ s) :
    s.card ≤ 2*d :=
  le_of_not_gt fun he => h (Finset.mem_biUnion.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,he⟩,hi⟩)

theorem large_bound (C : Finset (Finset I)) (d : ℕ) :
    2*d*(covered d C).card ≤ (2*d+1)*weight C := by
  let F := C.filter fun s => 2*d < s.card
  have hh : (covered d C).card ≤ ∑ s ∈ F, s.card := Finset.card_biUnion_le
  have hw : weight F ≤ weight C :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  apply le_trans (Nat.mul_le_mul_left _ hh)
  apply le_trans _ (Nat.mul_le_mul_left (2*d+1) hw)
  rw [weight,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s hs
  have hl := (Finset.mem_filter.mp hs).2
  have he : s.card=s.card-1+1 := by omega
  calc
    2*d*s.card = 2*d*(s.card-1)+2*d := by
      conv_lhs => rw [he]
      ring
    _ ≤ (2*d+1)*(s.card-1) := by rw [add_mul,one_mul]; omega

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
