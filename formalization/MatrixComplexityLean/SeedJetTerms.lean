import MatrixComplexityLean.SeedBivariate

/-! # Rectangular indexing of Taylor polynomials and a pure-axis witness -/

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

abbrev Idx := ℕ × ℕ
def grid (N : ℕ) := Finset.range N ×ˢ Finset.range N
def coeff (P : Series) (i : Idx) := if i.2 ≤ i.1 then entry P i.1 i.2 else 0
def poly (P : Series) (N : ℕ) (x y : ℝ) :=
  ∑ i ∈ grid N, coeff P i*x^(i.1-i.2)*y^i.2

theorem part (P : Series) (N : ℕ) (x y : ℝ) :
    P.partialSum N (x,y) = poly P N x y := by
  rw [poly,grid,Finset.sum_product]
  change (∑ i ∈ Finset.range N, P i (fun _ => (x,y))) = _
  apply Finset.sum_congr rfl
  intro i hi
  rw [expand_all]
  have h : Finset.range (i+1) ⊆ Finset.range N :=
    Finset.range_mono (Finset.mem_range.mp hi)
  refine Eq.trans ?_ (Finset.sum_subset h ?_)
  · apply Finset.sum_congr rfl
    intro j hj
    rw [coeff,if_pos (show j ≤ i from Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  intro j _ hj
  have he : ¬j ≤ i := by simpa using hj
  simp [coeff,he]

theorem vertical_term (P : Series) (n : ℕ) (y : ℝ) :
    P n (fun _ => (0,y)) = entry P n n*y^n := by
  rw [expand_all,Finset.sum_eq_single n]
  · simp
  · intro j hj he
    have hn : n-j ≠ 0 := by rw [Finset.mem_range] at hj; omega
    simp [zero_pow hn]
  simp

theorem vertical_coeff {g : Plane → ℝ} {P : Series}
    (h : HasFPowerSeriesAt g P 0)
    (he : ¬∀ᶠ t in 𝓝 (0:ℝ), g (0,t)=0) : ∃ n, coeff P (n,n) ≠ 0 := by
  by_contra! hp
  apply he
  have ht : Tendsto (fun t : ℝ => ((0,t):Plane)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually h.eventually_hasSum] with t hh
  have h0 (n) : entry P n n=0 := by simpa [coeff] using hp n
  simp only [vertical_term,h0,zero_mul,zero_add] at hh
  exact hh.unique hasSum_zero

end Arcs

end MatrixComplexity.LimitedRandomness
