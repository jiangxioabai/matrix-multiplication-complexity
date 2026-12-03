import MatrixComplexityLean.DeltaRankSymmetry

/-!
# Rectangular ranks of the products in a Delta chunk

With the chunk width bounded by the number of value channels, the shared
Gram products and the channel-specific products all fit the same
rectangular rank budget.
-/

namespace MatrixComplexity.DeltaRule

abbrev ProductRankAtMost (m n p rank : ℕ) : Prop :=
  Nonempty (CoefficientDecomposition
    (rectangularCoefficients (I := Fin m) (J := Fin n) (K := Fin p)) (Fin rank))

/-- Rank budgets for the two Gram products, the two products with the
incoming state, the residual solve and masked output products, the outgoing
state product, and the square products within triangular inversion. -/
theorem chunkProductRankAtMost {width channels state rank : ℕ}
    (hwidth : width ≤ channels) (hchannels : channels ≤ state)
    (h : ProductRankAtMost channels state channels rank) :
    ProductRankAtMost width state width rank ∧
    ProductRankAtMost width state channels rank ∧
    ProductRankAtMost width width channels rank ∧
    ProductRankAtMost state width channels rank ∧
    ∀ j ≤ width, ProductRankAtMost j j j rank := by
  obtain ⟨D⟩ := h
  have hwState := hwidth.trans hchannels
  refine ⟨⟨restrictRectangularShape hwidth le_rfl hwidth D⟩,
    ⟨restrictRectangularShape hwidth le_rfl le_rfl D⟩,
    ⟨restrictRectangularShape hwidth hwState le_rfl D⟩,
    ⟨restrictRectangularShape le_rfl hwidth le_rfl (rotateRectangularCoefficients D)⟩, ?_⟩
  intro j hj
  exact ⟨restrictRectangularShape (hj.trans hwidth) (hj.trans hwState) (hj.trans hwidth) D⟩

end MatrixComplexity.DeltaRule
