import MatrixComplexityLean.ClippingGramIdentities
import Mathlib.Topology.Algebra.Order.Field

/-!
# An open region where the clipped and plain aggregates agree
-/

namespace MatrixComplexity.PerExampleGradientClipping

open scoped Matrix
open Set

variable {E T I J : Type*} [Fintype E] [Fintype T] [Fintype I] [Fintype J]

abbrev AggregateInput (E T I J : Type*) := (E × T × I) ⊕ (E × T × J)

def aggregateFeatures (z : AggregateInput E T I J → ℝ) (e : E) : Matrix T I ℝ :=
  fun t i => z (.inl (e, t, i))

def aggregateBackprop (z : AggregateInput E T I J → ℝ) (e : E) : Matrix T J ℝ :=
  fun t j => z (.inr (e, t, j))

private theorem continuous_aggregate_norm (e : E) :
    Continuous (fun z : AggregateInput E T I J → ℝ =>
      frobeniusSq ((aggregateFeatures z e)ᵀ * aggregateBackprop z e)) := by
  simp only [frobeniusSq, Matrix.mul_apply, Matrix.transpose_apply, aggregateFeatures, aggregateBackprop]
  have hc (a : AggregateInput E T I J) : Continuous (fun z : AggregateInput E T I J → ℝ => z a) :=
    continuous_apply _
  exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
    (continuous_finsetSum _ (fun t _ =>
      (hc (.inl (e, t, i))).mul (hc (.inr (e, t, j))))).pow 2))

/-- The equality with the plain stacked product holds throughout an open
neighborhood of the all-zero input. -/
theorem exists_open_neutral_region :
    ∃ U : Set (AggregateInput E T I J → ℝ), IsOpen U ∧ 0 ∈ U ∧
      ∀ z ∈ U, (∑ e, clippedMatrix ((aggregateFeatures z e)ᵀ * aggregateBackprop z e)) =
        (stackedExamples (aggregateFeatures z))ᵀ * stackedExamples (aggregateBackprop z) := by
  let normSq (e : E) (z : AggregateInput E T I J → ℝ) :=
    frobeniusSq ((aggregateFeatures z e)ᵀ * aggregateBackprop z e)
  let U : Set (AggregateInput E T I J → ℝ) := ⋂ e, normSq e ⁻¹' Iio (1 : ℝ)
  refine ⟨U, ?_, ?_, ?_⟩
  · exact isOpen_iInter_of_finite (fun e => isOpen_Iio.preimage (continuous_aggregate_norm e))
  · simp [U, normSq, frobeniusSq, Matrix.mul_apply, Matrix.transpose_apply,
      aggregateFeatures, aggregateBackprop]
  · intro z hz
    apply clippedBatch_eq_stacked_of_small
    intro e
    exact (show normSq e z < 1 from (mem_iInter.mp hz) e).le

end MatrixComplexity.PerExampleGradientClipping
