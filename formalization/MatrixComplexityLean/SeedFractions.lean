import MatrixComplexityLean.SeedRecovery

/-! # Linear denominators and cancellation of coincident fractions -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Geometry.Double

variable [Fintype I] {c l : I → ℝ} {a b t z : ℝ}

def fractions (l c : I → ℝ) (t : ℝ) := ∑ i, c i / (1+t*l i)
def cancelled (l c : I → ℝ) := ∀ᶠ t in 𝓝[≠] (0:ℝ), fractions l c t = 0

theorem near_den (l : I → ℝ) : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, 1+t*l i ≠ 0 := by
  refine eventually_all.mpr fun i => ?_
  exact (show Continuous (fun t => 1+t*l i) by fun_prop).continuousAt.continuousWithinAt
    |>.eventually_ne (by simp)

theorem frac_limit (l c : I → ℝ) :
    Tendsto (fractions l c) (𝓝[≠] (0:ℝ)) (𝓝 (∑ i, c i)) := by
  have hc : ContinuousAt (fractions l c) 0 := by
    unfold fractions
    fun_prop (disch:=simp)
  simpa [fractions] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))

theorem frac_zero (l c : I → ℝ) : ∀ᶠ t in 𝓝[≠] (0:ℝ),
    fractions l c t = (∑ i, c i) - t * fractions l (fun i => l i*c i) t := by
  filter_upwards [near_den l] with t ht
  rw [fractions,fractions,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := ht i
  field_simp; ring

theorem cancelled.sum (h : cancelled l c) : ∑ i, c i = 0 :=
  tendsto_nhds_unique (frac_limit l c)
    (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))

theorem cancelled.peel (h : cancelled l c) (a : ℝ) :
    cancelled l (fun i => (l i-a)*c i) := by
  filter_upwards [h,frac_zero l c,self_mem_nhdsWithin] with t ht he hn
  rw [ht,h.sum,zero_sub,eq_comm,neg_eq_zero] at he
  have hz := (mul_eq_zero.mp he).resolve_left hn
  have hf : fractions l (fun i => (l i-a)*c i) t =
      fractions l (fun i => l i*c i) t - a * fractions l c t := by
    rw [fractions,fractions,fractions,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hf,hz,ht]; ring

end Geometry.Double

end MatrixComplexity.LimitedRandomness
