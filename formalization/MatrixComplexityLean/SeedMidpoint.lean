import MatrixComplexityLean.SeedConormal
import MatrixComplexityLean.SeedMidSolve

/-! # Transport along a linear space of output errors by the exact midpoint identity -/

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

open Link
variable (L : MapV ℝ (XYZ p d q) I) (u : XY p d q → ℝ)


theorem midpoint (x : XY p d q → ℝ) :
    L (graphPoint (u+x)) = L (graphPoint u) + slope L (u+(1/2:ℝ) • x) x := by
  rw [slope,LinearMap.comp_apply,← map_add]
  congr 1
  funext i
  rcases i with i|i
  · rfl
  · change prodVal (u+x) i = prodVal u i + prod2 (u+(1/2:ℝ) • x) x i
    simp only [prodVal,prod2,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem diff_out (e : Zed p q → ℝ) :
    L (translate u e) = L (graphPoint u) + window L e := by
  rw [window,LinearMap.comp_apply,← map_add]
  congr 1
  funext i
  rcases i with i|i
  · simp [translate,graphPoint,zz,merge]
  · rfl

/-- A common annihilator of the conormals can be moved onto the graph.
The implicit equation uses the derivative at the midpoint. -/
theorem transport (top : NoRetraction) {E : Set (Zed p q → ℝ)}
    (hr : ∀ᶠ v in 𝓝 u, linearSize (pull L v) ≤ linearSize (pull L u))
    (he : ∀ᶠ v in 𝓝 u, ∀ e ∈ E, ∀ w ∈ normals L v, dp e w = 0)
    {P : (XY p d q → ℝ) → Prop} (hp : ∀ᶠ v in 𝓝 u, P v) :
    ∀ᶠ e in 𝓝 (0 : Zed p q → ℝ), e ∈ E →
      ∃ v, P v ∧ L (translate u e) = L (graphPoint v) := by
  let D := fun x => slope L (u+(1/2:ℝ) • x)
  obtain ⟨G,hG⟩ := chart (D:=D) (fun v => (slope_cont L v).comp (by fun_prop)) 0
  have ht (t : ℝ) : Tendsto (fun x => u+t • x) (𝓝 0) (𝓝 u) := by
    simpa using (show Continuous (fun x => u+t • x) by fun_prop).tendsto 0
  let Q := fun x => P (u+x) ∧ ∀ e ∈ E, D x (G x (window L e)) = window L e
  have ha : ∀ᶠ x in 𝓝 0, Q x ∧
      ∀ y, ContinuousAt (fun r : (XY p d q → ℝ) × (I → ℝ) => G r.1 r.2) (x,y) := by
    filter_upwards [hG,(ht 1).eventually hp,(ht (1/2)).eventually hr,
      (ht (1/2)).eventually he] with x hx hp' hr' he'
    refine ⟨⟨by simpa using hp',?_⟩,hx.2.2⟩
    intro e h
    obtain ⟨w,hw⟩ := (test_out L _ e).mpr (he' e h)
    change D x w = _ at hw
    rw [← hw]
    apply hx.2.1
    simpa [pull,D,rank_adj] using hr'
  have hw : Tendsto (window L) (𝓝 0) (𝓝 0) := by
    simpa using (window L).continuous_of_finiteDimensional.tendsto 0
  filter_upwards [hw.eventually (small_fixed top G ha)] with e h he
  obtain ⟨x,hq,hx⟩ := h
  refine ⟨u+x,hq.1,?_⟩
  rw [diff_out,midpoint,add_right_inj]
  change window L e = D x x
  exact (hq.2 e he).symm.trans (congrArg (D x) hx.symm)

end Geometry

end MatrixComplexity.LimitedRandomness
