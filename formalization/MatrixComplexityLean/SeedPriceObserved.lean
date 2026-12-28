import MatrixComplexityLean.SeedPriceSensitivity

/-! # Observable acceptance and counters under arbitrary seed laws -/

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
open scoped ENNReal
variable [MeasurableSpace A] {μ : Measure A} {D : Deck A ℝ p d q}
    {u : XY p d q → ℝ} {c ε : ℝ}

/-- The joint observability conditions used for an arbitrary law on
finite trees. They concern the executions alone. -/
structure Observed (D : Deck A ℝ p d q) : Prop where
  answer : MeasurableSet {z : A × (XYZ p d q → ℝ) | z.2 ∈ yes (D z.1)}
  gates : Measurable (fun z : A × (XYZ p d q → ℝ) => (D z.1 z.2).gates)
  work : Measurable (fun z : A × (XYZ p d q → ℝ) => (D z.1 z.2).work)

def onGraph (p d q : ℕ) (z : A × (XY p d q → ℝ)) := (z.1,graphPoint z.2)
def shiftBy (i : XYZ p d q) (n : ℕ) (z : A × (XY p d q → ℝ)) :=
  (z.1,tweak z.2 i n)

theorem graph_meas : Measurable (onGraph (A:=A) p d q) := by
  have he : Continuous (fun x : XY p d q → ℝ => graphPoint x) :=
    continuous_iff_continuousAt.mpr fun x => (analytic_graph x).continuousAt
  exact measurable_fst.prodMk (he.measurable.comp measurable_snd)

theorem moved_meas (i : XYZ p d q) (n : ℕ) : Measurable (shiftBy (A:=A) i n) := by
  exact measurable_fst.prodMk ((graph_meas (A:=A) (p:=p) (d:=d) (q:=q)).snd.add
    measurable_const)

theorem each_flag (h : Observed D) (i : XYZ p d q) :
    MeasurableSet {z : A × (XY p d q → ℝ) | i ∈ flags z.2 (yes (D z.1))} := by
  have hh : MeasurableSet {z : A × (XY p d q → ℝ) |
      ∀ᶠ n in atTop, tweak z.2 i n ∈ yes (D z.1)} := by
    simp_rw [eventually_atTop,setOf_exists,setOf_forall]
    exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => h.answer.preimage (moved_meas i n)
  simp only [flags,Finset.mem_filter,Finset.mem_univ,true_and]
  exact (h.answer.preimage graph_meas).diff hh

theorem count_meas (h : Observed D) :
    Measurable (fun z : A × (XY p d q → ℝ) => (flags z.2 (yes (D z.1))).card) := by
  have he (z : A × (XY p d q → ℝ)) : (flags z.2 (yes (D z.1))).card =
      ∑ i : XYZ p d q, if i ∈ flags z.2 (yes (D z.1)) then 1 else 0 := by
    rw [Finset.sum_boole]
    simp
  simp_rw [he]
  exact Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (each_flag h i) measurable_const measurable_const

end Accounting

end Machines

end MatrixComplexity.LimitedRandomness
