import MatrixComplexityLean.SeedPriceMinor

/-! # Local freedom of every small set of input coordinates -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Accounting
open Deck Geometry
variable [Fintype I] [Fintype J]
variable {L : MapV ℝ (XYZ p d q) I} {u : XY p d q → ℝ}

open Link
theorem onto_near (top : NoRetraction) (hs : Function.Surjective (slope L u))
    {U : Set (XY p d q → ℝ)} (h : U ∈ 𝓝 u) :
    ∀ᶠ y in 𝓝 (graphPoint u), ∃ x ∈ U, L y = L (graphPoint x) := by
  let D := fun x => slope L (u+(1/2:ℝ) • x)
  obtain ⟨G,hG⟩ := Geometry.chart (D:=D) (fun v => (slope_cont L v).comp (by fun_prop)) 0
  have he : linearSize (D 0) = size I := by simpa [D] using rank_of_onto _ hs
  have ht : Tendsto (fun x => u+x) (𝓝 0) (𝓝 u) := by
    simpa using (show Continuous (fun x => u+x) by fun_prop).tendsto 0
  let Q := fun x => u+x ∈ U ∧ ∀ y, D x (G x y) = y
  have ha : ∀ᶠ x in 𝓝 0, Q x ∧
      ∀ y, ContinuousAt (fun r : (XY p d q → ℝ) × (I → ℝ) => G r.1 r.2) (x,y) := by
    filter_upwards [hG,ht.eventually (eventually_mem_set.mpr h)] with x hx hu
    have hl : linearSize (D x) ≤ linearSize (D 0) := by
      rw [he]
      simpa [size] using (LinearMap.range (D x)).finrank_le
    refine ⟨⟨hu,?_⟩,hx.2.2⟩
    intro y
    obtain ⟨w,rfl⟩ := onto_of_rank _ ((le_antisymm hl hx.1).trans he) y
    exact hx.2.1 hl w
  have hw : Tendsto (fun y => L y - L (graphPoint u)) (𝓝 (graphPoint u)) (𝓝 0) := by
    simpa using! (L.continuous_of_finiteDimensional.sub
      (continuous_const (y:=L (graphPoint u)))).tendsto (graphPoint u)
  filter_upwards [hw.eventually (small_fixed top G ha)] with y hy
  obtain ⟨x,hq,hx⟩ := hy
  refine ⟨u+x,hq.1,?_⟩
  rw [Geometry.midpoint,add_comm,← sub_eq_iff_eq_add]
  change _ = D x x
  exact (hq.2 _).symm.trans (congrArg (D x) hx.symm)

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
