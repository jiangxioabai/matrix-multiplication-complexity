import MatrixComplexityLean.SeedPriceMeans

/-! # Uniform small integer rank-one measurements detect a prescribed nonzero error -/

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
variable [Fintype A] [Fintype X] [Fintype I] [Fintype J] [Fintype B]
  {g f : A → ℝ} {z : ℝ}

def vec (f : I → Fin l) (i : I) := ((f i).val : ℝ)

theorem hit [NeZero l] (x : I → ℝ) (hx : x ≠ 0) :
    avg (fun f : I → Fin l => mark (dp (vec f) x = 0)) ≤ 1/l := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  rw [resample i]
  conv_rhs => rw [← constant (A:=I → Fin l) (1/l)]
  apply compare
  intro g
  have hk : size (Fin l) = l := Fintype.card_fin _
  conv_rhs => rw [← hk]
  apply rare
  intro a b ha hb
  have he : dp (vec (Function.update g i a)-vec (Function.update g i b)) x = 0 := by
    rw [dp_sub,ha,hb,sub_self]
  rw [dp,Finset.sum_eq_single i] at he
  · have hh := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hi)
    apply Fin.ext
    simpa [vec] using hh
  · intro j _ hj
    simp [vec,Function.update_of_ne hj]
  simp

abbrev Sample (I J : Type) (l : ℕ) := (J → Fin l) × (I → Fin l)

def weightPair (w : Sample I J l) (i : I × J) := vec w.2 i.1 * vec w.1 i.2
def measureRow (y : J → Fin l) (E : I × J → ℝ) (i : I) :=
  dp (vec y) (fun j => E (i,j))

theorem decompose (w : Sample I J l) (E : I × J → ℝ) :
    dp (weightPair w) E = dp (vec w.2) (measureRow w.1 E) := by
  simp only [dp,weightPair,measureRow,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

theorem anti_concentrate [NeZero l] (E : I × J → ℝ) (hE : E ≠ 0) :
    avg (fun w : Sample I J l => mark (dp (weightPair w) E = 0)) ≤ 2/l := by
  obtain ⟨⟨i,j⟩,hi⟩ := Function.ne_iff.mp hE
  have he : (fun j => E (i,j)) ≠ 0 := fun h => hi (congrFun h j)
  rw [avg_pair]
  have h (y : J → Fin l) : avg (fun x : I → Fin l => mark (dp (weightPair (y,x)) E = 0)) ≤
      mark (measureRow y E i = 0) + 1/l := by
    by_cases hy : measureRow y E i = 0
    · simp only [hy,mark,if_true]
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      conv_rhs => rw [← constant (A:=I → Fin l) 1]
      exact compare fun _ => (mark_range _).2
    simp only [decompose]
    have hz : measureRow y E ≠ 0 := fun h => hy (congrFun h i)
    exact (hit _ hz).trans (le_add_of_nonneg_left (mark_range _).1)
  apply (compare h).trans
  rw [avg_add,constant]
  have ht : avg (fun y : J → Fin l => mark (measureRow y E i=0)) ≤ 1/l := hit _ he
  rw [show (2:ℝ) = 1+1 by norm_num,add_div]
  exact add_le_add_left ht _

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
