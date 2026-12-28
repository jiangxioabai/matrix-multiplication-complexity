import MatrixComplexityLean.SeedConormal

/-! # Differentiating conormals without a differentiable frame -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Geometry

variable (L : MapV ℝ (XYZ p d q) I) (u : XY p d q → ℝ)


theorem normal_image (hr : ∀ᶠ v in 𝓝 u, linearSize (pull L v) ≤ linearSize (pull L u))
    {w : Zed p q → ℝ} (hw : w ∈ normals L u) (x : XY p d q → ℝ) :
    adj (jacobian x) w ∈ LinearMap.range (pull L u) := by
  obtain ⟨a,ha,rfl⟩ := hw
  obtain ⟨f,hf,hk⟩ := section_ker (pull_cont L) hr ha
  apply (orth_ker _ _).mpr
  intro y hy
  have hy' : slope L u y = 0 := by simpa [pull,adj_adj] using hy
  let r := fun t : ℝ => u+t • x
  have ht : Tendsto r (𝓝[≠] 0) (𝓝 u) := by
    simpa [r] using ((show Continuous r by unfold r; fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:={0}ᶜ))
  let z := window L (prod2 x y)
  have he : ∀ᶠ t in 𝓝[≠] (0:ℝ), dp z (f (r t)) = 0 := by
    filter_upwards [ht.eventually hk,self_mem_nhdsWithin] with t ht h0
    have hh := adj_spec (slope L (r t)) y (f (r t))
    change _ = dp y (pull L (r t) (f (r t))) at hh
    rw [ht,dp_nil] at hh
    unfold r at hh
    rw [variation,hy',zero_add,dp_scale] at hh
    exact (mul_eq_zero.mp hh).resolve_left h0
  have hz := ((dotDual z).continuous_of_finiteDimensional.tendsto a).comp (hf.comp ht)
  have hh : dp z a = 0 := tendsto_nhds_unique hz (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))
  rw [dp_comm,← adj_spec,← adj_spec]
  exact hh

end Geometry

end MatrixComplexity.LimitedRandomness
