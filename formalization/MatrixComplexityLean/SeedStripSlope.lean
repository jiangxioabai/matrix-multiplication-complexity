import MatrixComplexityLean.SeedPersistJet

/-! # The mean value estimate along the new direction -/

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

def Partial (f g : Plane → ℝ) :=
  ∀ᶠ z in 𝓝 (0:Plane), HasDerivAt (fun t => f (z.1,t)) (g z) z.2

theorem compare_values {x : ℝ} (hx : 0 < x)
    (h : ∀ t ∈ Icc 0 x, HasDerivAt F (G t) t) :
    ∃ z ∈ Icc 0 x, F x-F 0=G z*x := by
  have hc : ContinuousOn F (Icc 0 x) := fun t ht => (h t ht).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope F G hx hc
    (fun t ht => h t (Ioo_subset_Icc_self ht))
  refine ⟨z,Ioo_subset_Icc_self hz,?_⟩
  rw [sub_zero,eq_div_iff hx.ne'] at he
  exact he.symm

theorem change_estimate {c : ℝ} (hc : 0 < c)
    (ha : 0 < a) (hb : 0 < b) (hl : a ≤ b*k)
    (h : Partial f g) (hg : Uniform a b (b*k-a) g) :
    BoundedBy (b*k) (fun t => f (t^b,c*t^a) - f (t^b,0)) := by
  obtain ⟨C,hC,he⟩ := hg c hc
  refine ⟨C*c,mul_nonneg hC hc.le,?_⟩
  filter_upwards [eventually_between,he,strip_outer h ha hb hc] with t ht he hh
  have hp := mul_pos hc (pow_pos ht.1 a)
  have hs (z : ℝ) (hz : z ∈ Icc 0 (c*t^a)) : |z| ≤ c*t^a :=
    (abs_of_nonneg hz.1).trans_le hz.2
  obtain ⟨z,hz,hf⟩ := compare_values (F:=fun r => f (t^b,r)) (G:=fun r => g (t^b,r))
    hp (fun r hr => hh r (hs r hr))
  rw [hf,abs_mul,abs_of_pos hp]
  calc
    _ ≤ C*t^(b*k-a)*(c*t^a) := mul_le_mul_of_nonneg_right (he _ (hs z hz)) hp.le
    _ = C*c*(t^(b*k-a)*t^a) := by ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel hl]

theorem value_bound {c : ℝ} (hc : 0 < c)
    (ha : 0 < a) (hb : 0 < b) (hl : a ≤ b*k)
    (h : Partial f g) (hg : Uniform a b (b*k-a) g)
    (hf : BoundedBy k (fun t => f (t,0))) :
    BoundedBy (b*k) (fun t => f (t^b,c*t^a)) := by
  simpa using (change_estimate hc ha hb hl h hg).add (hf.reparam hb)

end Arcs

end MatrixComplexity.LimitedRandomness
