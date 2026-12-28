import MatrixComplexityLean.SeedOrder

/-! # Uniform control of a finite jet on weighted inputs -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Arcs
open Asymptotics
variable [Fintype I] [Fintype J]

variable {N : ℕ} {P : Series} {f g : Plane → ℝ} {F G : ℝ → ℝ}

theorem Uniform.add (h : Uniform a b k f) (hg : Uniform a b k g) :
    Uniform a b k (fun z => f z + g z) := by
  intro R hr
  obtain ⟨A,ha,he⟩ := h R hr
  obtain ⟨B,hb,hf⟩ := hg R hr
  refine ⟨A+B,add_nonneg ha hb,?_⟩
  filter_upwards [he,hf] with t ht hu s hs
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ht s hs) (hu s hs))

theorem Uniform.eval (h : Uniform a b k f) (c : ℝ) :
    BoundedBy k (fun t => f (t^b,c*t^a)) := by
  obtain ⟨C,hc,he⟩ := h (|c|+1) (by positivity)
  refine ⟨C,hc,?_⟩
  filter_upwards [eventually_between,he] with t ht hh
  apply hh
  rw [abs_mul,abs_of_pos (pow_pos ht.1 a)]
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht.1.le _)

theorem uniform_zero (a b k : ℕ) : Uniform a b k (fun _ => 0) :=
  fun _ _ => ⟨0,le_rfl,by simp⟩

theorem uniform_sum {A : Type} {F : A → Plane → ℝ} (s : Finset A)
    (h : ∀ i ∈ s, Uniform a b k (F i)) :
    Uniform a b k (fun z => ∑ i ∈ s, F i z) := by
  induction s using Finset.induction_on with
  | empty => simp; exact uniform_zero _ _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem uniform_monomial {i : Idx} (c : ℝ) (h : k ≤ weight a b i) :
    Uniform a b k (fun z => c*z.1^(i.1-i.2)*z.2^i.2) := by
  intro R hR
  refine ⟨|c| * R^i.2,by positivity,?_⟩
  filter_upwards [eventually_between] with t ht s hs
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_pow,abs_of_pos ht.1]
  calc
    _ ≤ |c| * (t^b)^(i.1-i.2)*(R*t^a)^i.2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs _) (mul_nonneg (abs_nonneg _) (pow_nonneg (pow_nonneg ht.1.le _) _))
    _ = |c| * R^i.2*t^(weight a b i) := by rw [weight,pow_add,pow_mul,pow_mul,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.1.le ht.2 h) (by positivity)

theorem uniform_poly (h : ∀ i ∈ support P N, k ≤ weight a b i) :
    Uniform a b k (fun z => poly P N z.1 z.2) := by
  apply uniform_sum (F:=fun i z => coeff P i*z.1^(i.1-i.2)*z.2^i.2)
  intro i hi
  by_cases hc : coeff P i=0
  · simp only [hc,zero_mul]; exact uniform_zero _ _ _
  exact uniform_monomial _ (h _ (Finset.mem_filter.mpr ⟨hi,hc⟩))

end Arcs

end MatrixComplexity.LimitedRandomness
