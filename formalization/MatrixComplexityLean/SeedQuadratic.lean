import MatrixComplexityLean.SeedCancellation

/-! # A quadratic denominator against finitely many linear denominators -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Geometry.Double

variable [Fintype I] {c l : I → ℝ} {a b t z : ℝ}

def resolved (a b x y : ℝ) (l : I → ℝ) :=
  ∃ c, ∀ᶠ t in 𝓝[≠] (0:ℝ), (1+t*a+t^2*b)*fractions l c t = x+t*y

theorem resolved.normal (h : resolved a b x y l) :
    ∃ c : I → ℝ, (∑ i, c i)=x ∧ (∑ i, (a-l i)*c i)=y ∧
      cancelled l (fun i => chi a b (l i)*c i) := by
  obtain ⟨c,hc⟩ := h
  let s := ∑ i, c i
  let r := ∑ i, (a-l i)*c i
  have he : ∀ᶠ t in 𝓝[≠] (0:ℝ),
      s-x + t*(r-y) + t^2*fractions l (fun i => chi a b (l i)*c i) t = 0 := by
    filter_upwards [near_den l,hc] with t ht hh
    have hh' : (1+t*a+t^2*b)*fractions l c t =
        s + t*r + t^2*fractions l (fun i => chi a b (l i)*c i) t := by
      unfold fractions s r
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := ht i
      unfold chi
      field_simp
      ring
    linear_combination hh - hh'
  obtain ⟨h1,h2,h3⟩ := drop_frac he
  exact ⟨c,sub_eq_zero.mp h1,sub_eq_zero.mp h2,h3⟩

theorem resolved.root (h : resolved a b x y l) (hx : x ≠ 0) : ∃ i, chi a b (l i) = 0 := by
  by_contra! hn
  obtain ⟨c,hc,_,he⟩ := h.normal
  have ht := he.test (fun z => (chi a b z)⁻¹)
  apply hx
  rw [← hc,← ht]
  exact Finset.sum_congr rfl fun i _ => by have := hn i; field_simp

theorem resolved.repeated (h : resolved a b x y l) (z : ℝ)
    (ha : a=2*z) (hb : b=z^2) : y = z*x := by
  subst a b
  obtain ⟨c,hc,hr,he⟩ := h.normal
  have ht := he.test (fun w => (w-z)⁻¹)
  rw [← hc,← hr,← sub_eq_zero,Finset.mul_sum,← Finset.sum_sub_distrib,← neg_zero,← ht,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : l i=z
  · rw [h]; simp; ring
  have hn := sub_ne_zero.mpr h
  unfold chi
  field_simp
  ring

end Geometry.Double

end MatrixComplexity.LimitedRandomness
