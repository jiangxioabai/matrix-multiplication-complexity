import MatrixComplexityLean.SeedStripError
import MatrixComplexityLean.SeedWeightedLimit

/-! # Detecting new directions without losing any of the old ones -/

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

theorem analytic_detect (h : HasFPowerSeriesAt f P 0)
    (ha : 0 < a) (hb : 0 < b) (hm : k ≤ min a b * N)
    (he : ∃ i ∈ support P N, weight a b i < k) :
    ∀ᶠ c : ℕ in atTop, ¬BoundedBy k (fun t => f (t^b,(c:ℝ)*t^a)) := by
  filter_upwards [curve_detect hb he] with c hc hg
  apply hc
  simpa using hg.sub ((error_size h ha hb hm).eval c)

theorem old_size (h : ∀ i ∈ support P N, i.2=0 → k ≤ i.1) :
    Uniform 1 1 k (fun z => poly P N z.1 0) := by
  apply uniform_sum (F:=fun i z => coeff P i*z.1^(i.1-i.2)*0^i.2)
  intro i hi
  by_cases hc : coeff P i=0
  · simp only [hc,zero_mul]; exact uniform_zero _ _ _
  by_cases he : i.2=0
  · have hq : k ≤ weight 1 1 i := by
      simpa [weight,he] using h i (Finset.mem_filter.mpr ⟨hi,hc⟩) he
    simpa only [he,pow_zero] using uniform_monomial (coeff P i) hq
  simp only [zero_pow he,mul_zero]; exact uniform_zero _ _ _

theorem persist (h : AnalyticAt ℝ f 0) (he : ¬BoundedBy k (fun t => f (t,0)))
    (ha : 0 < a) (hb : 0 < b) {N : ℕ} (hn : k ≤ N) (hm : b*k ≤ min a b*N) :
    ∀ᶠ c : ℕ in atTop, ¬BoundedBy (b*k) (fun t => f (t^b,(c:ℝ)*t^a)) := by
  obtain ⟨P,hp⟩ := h
  apply analytic_detect hp ha hb hm
  by_contra! no
  have hh : ∀ i ∈ support P N, i.2=0 → k ≤ i.1 := by
    intro i hi e
    have hu := no _ hi
    simp only [weight,e,Nat.sub_zero,mul_zero,add_zero] at hu
    exact Nat.le_of_mul_le_mul_left hu hb
  have hs := (old_size hh).eval 0
  have hr := (error_size hp (a:=1) (b:=1) (N:=N) (by decide) (by decide)
    (show k ≤ min 1 1 * N by simpa using hn)).eval 0
  exact he (by simpa using hr.add hs)

theorem analytic_uniform (h : HasFPowerSeriesAt f P 0) (ha : 0 < a) (hb : 0 < b)
    (hm : k ≤ min a b*N) (hs : ∀ i ∈ support P N, k ≤ weight a b i) : Uniform a b k f := by
  simpa using (error_size h ha hb hm).add (uniform_poly hs)

end Arcs

end MatrixComplexity.LimitedRandomness
