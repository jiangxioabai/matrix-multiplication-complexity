import MatrixComplexityLean.RidgePowers
import MatrixComplexityLean.RidgeFrames
import MatrixComplexityLean.WeightedProductWork
import MatrixComplexityLean.CoefficientRankIndex
import MatrixComplexityLean.DeltaInnerBlocking

/-! # The complex to real rank conversion at arbitrary power levels -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open DeltaRule DeltaRule.RectangularRankPowerProgram AsymptoticCosts Filter
open scoped Topology

variable {m k n r d : ℕ} {a : ℝ}

theorem take_real {T : Cube I J L ℂ} (h : CoefficientRankAtMost T r) :
    CoefficientRankAtMost (fun e => (T e).re) (4*r) := by
  obtain ⟨ι,s,a,b,c,hc,ht⟩ := h
  let t := (s.disjSum s).disjSum (s.disjSum s)
  let re := fun (f : ι → I → ℂ) (i : ι) (x : I) => (f i x).re
  refine ⟨_,t,Sum.elim (Sum.elim (re a) (fun i x => -(a i x).im))
      (Sum.elim (fun i x => -(a i x).re) (fun i x => -(a i x).im)),
    Sum.elim (Sum.elim (fun i x => (b i x).re) (fun i x => (b i x).im))
      (Sum.elim (fun i x => (b i x).im) (fun i x => (b i x).re)),
    Sum.elim (Sum.elim (fun i x => (c i x).re) (fun i x => (c i x).re))
      (Sum.elim (fun i x => (c i x).im) (fun i x => (c i x).im)),?_,?_⟩
  · simp [t]; omega
  · intro e
    simp only [ht,Complex.re_sum,t,Finset.sum_disjSum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [re]; ring

private def tupleIndexEquiv (n d : ℕ) : Fin (n ^ d) ≃ (Fin d → Fin n) :=
  Fintype.equivOfCardEq (by simp)

private def tuplePair (m n d : ℕ) (z : Fin (m ^ d) × Fin (n ^ d)) (i : Fin d) :
    Fin m × Fin n :=
  (tupleIndexEquiv m d z.1 i, tupleIndexEquiv n d z.2 i)

private theorem matrixProductCoefficientPower_eq {m n d : ℕ}
    (x : Fin (m ^ d) × Fin (n ^ d)) (y : Fin (n ^ d) × Fin (m ^ d))
    (z : Fin (m ^ d) × Fin (m ^ d)) :
    coefficientTensorPower ((target m n)) d
      (tuplePair m n d x, tuplePair n m d y, tuplePair m m d z) =
        ((rectangularCoefficients x y z : ℝ):ℂ) := by
  let test (i : Fin d) :=
    (tuplePair m n d x i).1 = (tuplePair m m d z i).1 ∧
    (tuplePair m n d x i).2 = (tuplePair n m d y i).1 ∧
    (tuplePair n m d y i).2 = (tuplePair m m d z i).2
  have htest : x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 ↔ ∀ i, test i := by
    constructor
    · rintro ⟨h₁, h₂, h₃⟩ i
      simp [test, tuplePair, h₁, h₂, h₃]
    · intro h
      exact ⟨(tupleIndexEquiv m d).injective (funext fun i => (h i).1),
        (tupleIndexEquiv n d).injective (funext fun i => (h i).2.1),
        (tupleIndexEquiv m d).injective (funext fun i => (h i).2.2)⟩
  have hfactor (i : Fin d) :
      (target m n)
        (tuplePair m n d x i, tuplePair n m d y i, tuplePair m m d z i) =
          if test i then 1 else 0 := by
    simp [target,test]
  simp only [coefficientTensorPower, hfactor, rectangularCoefficients, htest, apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
  by_cases h : ∀ i, test i
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)


theorem real_power (h : Border (target m k) r) (d : ℕ) :
    Nonempty (RectangularDecomposition (m^d) (k^d) (m^d)
      (4*((d+1)^Fintype.card (TensorCoordinates m k m)*r^d))) := by
  obtain ⟨T,terms,a,b,c,hcard,he⟩ := take_real (complex_power h d)
  obtain ⟨A,B,C,hterms⟩ := exists_fin_rank_terms_of_card_le terms hcard a b c
  refine ⟨⟨fun t x => A t (tuplePair m k d x),fun t y => B t (tuplePair k m d y),
    fun t z => C t (tuplePair m m d z),?_⟩⟩
  intro x y z
  have hv := he (tuplePair m k d x,tuplePair k m d y,tuplePair m m d z)
  simp only [matrixProductCoefficientPower_eq,Complex.ofReal_re] at hv
  exact hv.trans (hterms _ _ _)

end MatrixComplexity.RidgePrediction
