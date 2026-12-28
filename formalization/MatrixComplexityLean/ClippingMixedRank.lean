import MatrixComplexityLean.ClippingBatchedRank
import MatrixComplexityLean.ArithmeticLocalMixed

/-!
# Mixed coefficients of a locally correct recovered program

Purely right-hand terms, including the wide instance's quadratic term,
can be arbitrary functions of the right-hand parameter. Only the slope
in the left parameter contributes to the mixed derivative tensor.
-/

namespace MatrixComplexity.PerExampleGradientClipping

open MatrixProductVerification.AnalyticRank MatrixComplexity.BilinearAlgorithms DeltaRule Filter Set
open scoped Topology

variable {X I J L : Type*}

theorem coefficientRankAtMost_of_local_mixed_formula {n : ℕ} (P : Program X n)
    (base : X → ℝ) (left : X → I → ℝ) (right : X → J → ℝ) (out : L → Fin n)
    (hreg : P.StandardRegularAt base) (constant : I × (J × L) → ℝ → ℝ)
    (slope tensor : I × (J × L) → ℝ)
    (hformula : ∀ e : I × (J × L),
      (fun p : ℝ × ℝ => P.eval (fun x => base x + p.1 * left x e.1 + p.2 * right x e.2.1)
          (out e.2.2)) =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))]
        (fun p => constant e p.2 + p.1 * (slope e + p.2 * tensor e))) :
    CoefficientRankAtMost tensor (2 * P.nonlinearCount) := by
  have hcoeff (e : I × (J × L)) :
      deriv (leftSlope fun s t => P.eval
        (fun x => base x + s * left x e.1 + t * right x e.2.1) (out e.2.2)) 0 = tensor e := by
    exact mixedDerivative_eq_coefficient_of_local_formula _ (constant e) (slope e) (tensor e) (hformula e)
  have hrank := coefficientRankAtMost_mixedDerivative_of_standardRegularAt P base left right out hreg
  have heq := funext hcoeff
  rwa [heq] at hrank

open scoped BigOperators in
/-- A mixed rank bound for the independent-products tensor yields a
batch decomposition with the same number of terms. -/
theorem batchedDecomposition_of_coefficientRankAtMost {h s p r : ℕ}
    (hT : CoefficientRankAtMost (fun e => independentCopies (H := Fin h)
      (rectangularCoefficients (I := Fin s) (J := Fin p) (K := Fin s))
      e.1 e.2.1 e.2.2) r) : Nonempty (BatchedCoefficientDecomposition h s p s r) := by
  classical
  obtain ⟨Terms, terms, a, b, c, hcard, hfactor⟩ := hT
  obtain ⟨A, B, C, hEq⟩ := exists_fin_rank_terms_of_card_le terms hcard a b c
  refine ⟨⟨A, B, C, fun x y z => ?_⟩⟩
  exact (hfactor (x, y, z)).trans (hEq x y z)

abbrev BatchProductIndex (h s p : ℕ) :=
  (Fin h × (Fin s × Fin p)) × ((Fin h × (Fin p × Fin s)) × (Fin h × (Fin s × Fin s)))

/-- A recovered circuit whose local mixed formula gives `h` independent
rectangular products has the full amortized nonlinear gate lower bound. -/
theorem nonlinearCount_lowerBound_of_independent_mixed_formula {h s p n : ℕ}
    {a : ℝ} (hh : 0 < h) (hs : 1 < s) (ha : 0 ≤ a) (hp : (s : ℝ) ^ a ≤ p)
    (P : Program X n) (base : X → ℝ)
    (left : X → Fin h × (Fin s × Fin p) → ℝ) (right : X → Fin h × (Fin p × Fin s) → ℝ)
    (out : Fin h × (Fin s × Fin s) → Fin n) (hreg : P.StandardRegularAt base)
    (constant : BatchProductIndex h s p → ℝ → ℝ) (slope : BatchProductIndex h s p → ℝ)
    (hformula : ∀ e,
      (fun q : ℝ × ℝ => P.eval (fun x => base x + q.1 * left x e.1 + q.2 * right x e.2.1)
          (out e.2.2)) =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))]
        (fun q => constant e q.2 + q.1 * (slope e + q.2 *
          independentCopies rectangularCoefficients e.1 e.2.1 e.2.2))) :
    (h : ℝ) * (s : ℝ) ^ rectangularRankExponent a ≤ (2 * P.nonlinearCount : ℕ) := by
  have r := coefficientRankAtMost_of_local_mixed_formula P base left right out hreg constant slope _ hformula
  obtain ⟨D⟩ := batchedDecomposition_of_coefficientRankAtMost r
  exact batched_rectangularRankExponent_lowerBound hh hs ha hp D

end MatrixComplexity.PerExampleGradientClipping
