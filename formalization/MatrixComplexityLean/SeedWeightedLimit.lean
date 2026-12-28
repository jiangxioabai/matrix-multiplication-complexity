import MatrixComplexityLean.SeedWeightLayer
import MatrixComplexityLean.SeedOrder

/-! # Reading the first nonzero coefficient on a weighted curve -/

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

theorem scale_power (c : ℝ) (h : w ≤ n) :
    Tendsto (fun t : ℝ => c*t^n/t^w) puncture (𝓝 (if n=w then c else 0)) := by
  by_cases e : n=w
  · subst n
    rw [if_pos rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_between] with t ht
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ ht.1.ne')).symm
  rw [if_neg e]
  have ht : Tendsto (fun t : ℝ => c*t^(n-w)) puncture (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp (pow_start (show 0 < n-w by omega))).1.const_mul c
  apply ht.congr'
  filter_upwards [eventually_between] with t ht
  rw [eq_div_iff (pow_ne_zero _ ht.1.ne'),mul_assoc,← pow_add,Nat.sub_add_cancel h]

theorem curve_term (c : ℝ) (i : Idx) (hi : w ≤ weight a b i) :
    Tendsto (fun t : ℝ => coeff P i*(t^b)^(i.1-i.2)*(c*t^a)^i.2/t^w) puncture
      (𝓝 (if weight a b i=w then coeff P i*c^i.2 else 0)) := by
  apply (scale_power (coeff P i*c^i.2) hi).congr'
  exact Eventually.of_forall fun t => by dsimp only; rw [weight,pow_add,pow_mul,pow_mul,mul_pow]; ring

theorem curve_limit (c : ℝ) (h : ∀ i ∈ support P N, w ≤ weight a b i) :
    Tendsto (fun t : ℝ => poly P N (t^b) (c*t^a)/t^w) puncture
      (𝓝 (∑ i ∈ layer P N a b w, coeff P i*c^i.2)) := by
  rw [layer,Finset.sum_filter]
  have ht := tendsto_finsetSum (support P N) (fun i hi => curve_term (P:=P) c i (h i hi))
  apply ht.congr'
  refine Eventually.of_forall fun t => ?_
  dsimp only
  rw [poly,Finset.sum_div]
  symm
  apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro i hi he
  simp [support,hi] at he
  simp [he]

theorem curve_detect (hb : 0 < b) (h : ∃ i ∈ support P N, weight a b i < k) :
    ∀ᶠ c : ℕ in atTop, ¬BoundedBy k (fun t : ℝ => poly P N (t^b) (c*t^a)) := by
  obtain ⟨i,hi,h⟩ := h
  obtain ⟨j,hj,hm⟩ := Finset.exists_min_image (support P N) (weight a b) ⟨_,hi⟩
  have he : (layer P N a b (weight a b j)).Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,rfl⟩⟩
  filter_upwards [layer_nonzero hb he] with c hc hz
  exact hc (tendsto_nhds_unique (curve_limit c hm) (hz.lower ((hm _ hi).trans_lt h)))

end Arcs

end MatrixComplexity.LimitedRandomness
