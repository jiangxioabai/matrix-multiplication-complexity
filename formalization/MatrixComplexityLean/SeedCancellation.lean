import MatrixComplexityLean.SeedFractions

/-! # Cancellation after an arbitrary change of weights on the slopes -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Geometry.Double

variable [Fintype I] {c l : I → ℝ} {a b t z : ℝ}

theorem cancelled.test (h : cancelled l c) (f : ℝ → ℝ) : ∑ i, c i * f (l i) = 0 := by
  suffices ∀ s : Finset ℝ, (∀ i, c i ≠ 0 → l i ∈ s) → ∑ i, c i * f (l i) = 0 from
    this (Finset.univ.image l) fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  intro s
  induction s using Finset.induction_on generalizing c f with
  | empty =>
    intro hs
    exact Finset.sum_eq_zero fun i _ => by
      have he : c i = 0 := Classical.byContradiction (fun hn => Finset.notMem_empty _ (hs i hn))
      rw [he,zero_mul]
  | @insert x s hx ih =>
    intro hs
    let g := fun y => (f y - f x)/(y-x)
    have h1 (i) : (l i-x)*c i ≠ 0 → l i ∈ s := by
      intro he
      obtain ⟨h₀,hc⟩ := mul_ne_zero_iff.mp he
      exact (Finset.mem_insert.mp (hs i hc)).resolve_left (sub_ne_zero.mp h₀)
    have h2 := ih (h.peel x) g h1
    have h3 (i) : c i*f (l i) = (l i-x)*c i*g (l i) + c i*f x := by
      by_cases e : l i=x
      · simp [e]
      have he := sub_ne_zero.mpr e
      unfold g
      field_simp
      ring
    simp only [h3,Finset.sum_add_distrib,h2,← Finset.sum_mul,h.sum,zero_mul,add_zero]

def chi (a b x : ℝ) := x^2-a*x+b

/-- The constant and linear coefficients of a polynomial of degree at most
one are determined by its values at nonzero arguments arbitrarily close to zero. -/
theorem two_coeff {x y : ℝ} (h : ∀ᶠ t in 𝓝[≠] (0:ℝ), x+t*y = 0) : x=0 ∧ y=0 := by
  have ht : Tendsto (fun t : ℝ => x+t*y) (𝓝[≠] 0) (𝓝 x) := by
    simpa using ((show Continuous (fun t : ℝ => x+t*y) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:={0}ᶜ))
  have hx : x=0 := tendsto_nhds_unique ht (tendsto_const_nhds.congr'
    (h.mono fun _ e => e.symm))
  obtain ⟨t,he,hn⟩ := (h.and (show ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 from self_mem_nhdsWithin)).exists
  rw [hx,zero_add] at he
  exact ⟨hx,(mul_eq_zero.mp he).resolve_left hn⟩

theorem drop_frac {x y : ℝ}
    (h : ∀ᶠ t in 𝓝[≠] (0:ℝ), x + t*y + t^2*fractions l c t = 0) :
    x=0 ∧ y=0 ∧ cancelled l c := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hz : Tendsto (fun t => x+t*y+t^2*fractions l c t) (𝓝[≠] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x) |>.add
      (ht.mul (tendsto_const_nhds (x:=y)))).add ((ht.pow 2).mul (frac_limit l c))
  have hx := tendsto_nhds_unique hz (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  have h1 : ∀ᶠ t in 𝓝[≠] (0:ℝ), y+t*fractions l c t = 0 := by
    filter_upwards [h,self_mem_nhdsWithin] with t he hn
    apply mul_left_cancel₀ (show t≠0 from hn)
    rw [hx] at he
    linear_combination he
  have h2 : Tendsto (fun t => y+t*fractions l c t) (𝓝[≠] 0) (𝓝 y) := by
    simpa using (tendsto_const_nhds (x:=y)).add (ht.mul (frac_limit l c))
  have hy := tendsto_nhds_unique h2 (tendsto_const_nhds.congr' (h1.mono fun _ e => e.symm))
  refine ⟨hx,hy,?_⟩
  filter_upwards [h1,self_mem_nhdsWithin] with t he hn
  rw [hy,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left hn

end Geometry.Double

end MatrixComplexity.LimitedRandomness
