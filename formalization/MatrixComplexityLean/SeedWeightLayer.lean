import MatrixComplexityLean.SeedContact

/-! # Terms of least weight cannot cancel for all integer coefficients -/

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

def layer (P : Series) (N a b w : ℕ) :=
  (support P N).filter (fun i => weight a b i=w)

theorem weight_equal (hb : 0 < b) {i j : Idx} (hi : coeff P i ≠ 0) (hj : coeff P j ≠ 0)
    (hw : weight a b i=weight a b j) (he : i.2=j.2) : i=j := by
  have h1 : i.2 ≤ i.1 := by by_contra hn; simp [coeff,hn] at hi
  have h2 : j.2 ≤ j.1 := by by_contra hn; simp [coeff,hn] at hj
  rw [weight,weight,he] at hw
  have hf := Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel hw)
  exact Prod.ext (by omega) he

theorem layer_nonzero (hb : 0 < b) (h : (layer P N a b w).Nonempty) :
    ∀ᶠ c : ℕ in atTop, ∑ i ∈ layer P N a b w, coeff P i * (c:ℝ)^i.2 ≠ 0 := by
  let S := layer P N a b w
  let Q : Polynomial ℝ := ∑ i ∈ S, Polynomial.C (coeff P i) * Polynomial.X ^ i.2
  have he : Q ≠ 0 := by
    obtain ⟨j,hj⟩ := h
    have ht (i) (hi : i ∈ S) : coeff P i ≠ 0 ∧ weight a b i=w :=
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2,(Finset.mem_filter.mp hi).2⟩
    intro hz
    have hg := congrArg (fun q : Polynomial ℝ => q.coeff j.2) hz
    simp only [Q,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_zero] at hg
    rw [Finset.sum_eq_single_of_mem j hj] at hg
    · exact (ht j hj).1 (by simpa using hg)
    intro i hi hn
    apply if_neg
    intro hd
    exact hn (weight_equal hb (ht i hi).1 (ht j hj).1 ((ht i hi).2.trans (ht j hj).2.symm) hd.symm)
  have ht : Tendsto (fun c : ℕ => (c:ℝ)) atTop cofinite :=
    tendsto_natCast_atTop_atTop.mono_right atTop_le_cofinite
  filter_upwards [ht.eventually (Polynomial.eventually_eval_ne_zero_cofinite he)] with c hc
  simpa [Q,Polynomial.eval_finsetSum,S] using hc

end Arcs

end MatrixComplexity.LimitedRandomness
