import MatrixComplexityLean.SeedFirstCriterion

/-! # Finite averages and independent resampling -/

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

def avg (f : A → ℝ) := (∑ a, f a)/size A

theorem constant [Nonempty A] (z : ℝ) : avg (fun _ : A => z) = z := by
  have hh : (size A:ℝ) ≠ 0 := by simp [size,Fintype.card_ne_zero]
  simp only [avg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hh

theorem compare (h : ∀ a, g a ≤ f a) : avg g ≤ avg f :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _) (by positivity)

theorem avg_add : avg (fun x => f x+g x) = avg f+avg g := by
  simp [avg,Finset.sum_add_distrib,add_div]

theorem avg_scale (a : ℝ) (f : A → ℝ) : avg (fun x => a*f x) = a*avg f := by
  rw [avg,avg,← Finset.mul_sum,mul_div_assoc]

theorem avg_total (s : Finset B) (g : B → A → ℝ) :
    avg (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, avg (g i) := by
  unfold avg
  rw [Finset.sum_comm,Finset.sum_div]

theorem avg_pair (f : A × B → ℝ) :
    avg f = avg (fun a => avg (fun b => f (a,b))) := by
  simp only [avg,Fintype.sum_prod_type,← Finset.sum_div,size,Fintype.card_prod,
    Nat.cast_mul,div_div,mul_comm]

theorem avg_equiv (e : A ≃ B) (f : B → ℝ) : avg (fun a => f (e a)) = avg f := by
  simp [avg,Equiv.sum_comp e f,size,Fintype.card_congr e]

def swapDraw (i : I) : ((I → X) × X) ≃ ((I → X) × X) where
  toFun u := (Function.update u.1 i u.2,u.1 i)
  invFun u := (Function.update u.1 i u.2,u.1 i)
  left_inv u := by simp
  right_inv u := by simp

theorem resample [Nonempty X] (i : I) (f : (I → X) → ℝ) :
    avg f = avg (fun g => avg (fun x => f (Function.update g i x))) := by
  have h := avg_equiv (swapDraw (X:=X) i) (fun u => f u.1)
  rw [avg_pair,avg_pair (fun u => f u.1)] at h
  simpa [swapDraw,constant] using h.symm

def mark (p : Prop) : ℝ := if p then 1 else 0

theorem mark_range (p : Prop) : 0 ≤ mark p ∧ mark p ≤ 1 := by
  unfold mark
  split <;> norm_num

theorem rare (p : A → Prop) (h : ∀ x y, p x → p y → x = y) :
    avg (fun a => mark (p a)) ≤ 1/size A := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [mark,Finset.sum_boole]
  have hl : (Finset.univ.filter p).card ≤ 1 := Finset.card_le_one.mpr
    fun a ha b hb => h a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  exact_mod_cast hl

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
