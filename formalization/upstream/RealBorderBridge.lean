import MatrixComplexityLean.AlgebraicBorderRank
import MatrixComplexityLean.CoefficientRankIndex
import OAI.LinearAlgebra.SpectralBooks.BorderRank
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Compatibility with the OpenAI Math coefficient tensors

The local matrix pairing indexes the third factor by (row, column). The
upstream cyclic tensor uses (column, row).
-/

noncomputable section

namespace MatrixComplexity.BilinearAlgorithms

open OAI.LinearAlgebra.SpectralBooks
open OAI.MatrixMultiplication.Foundation

private theorem upstream_rankAtMost_of_coefficientRankAtMost
    {K : Type*} [CommSemiring K] {I J L : Type*}
    {T : I × (J × L) → K} {r : ℕ} (hT : CoefficientRankAtMost T r) :
    Tensor.RankAtMost (fun i j k => T (i, j, k)) r := by
  obtain ⟨ι, terms, a, b, c, hc, h⟩ := hT
  obtain ⟨A, B, C, hpad⟩ := exists_fin_rank_terms_of_card_le terms hc a b c
  exact ⟨A, B, C, funext fun i => funext fun j => funext fun k => (h (i, j, k)).trans (hpad i j k)⟩

/-- Compare the real coefficient limit with upstream's geometric rank test
over the chosen algebraic closure of the reals. -/
theorem upstream_geometricBorderRankAtMost_of_realCoefficientBorderRankAtMost
    {I J L : Type*} {T : I × (J × L) → ℝ} {r : ℕ}
    (hT : T ∈ closure {U | CoefficientRankAtMost U r}) :
    GeometricBorderRankAtMost (fun i j k => T (i, j, k)) r := by
  let _ : IsAlgClosure ℝ ℂ := ⟨Complex.isAlgClosed, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩
  let e := IsAlgClosure.equiv ℝ (AlgebraicClosure ℝ) ℂ
  have hc : InZariskiClosure {U : I × (J × L) → ℂ | CoefficientRankAtMost U r}
      (fun t => (T t : ℂ)) :=
    inZariskiClosure_of_mem_closure Complex.ofRealHom Complex.continuous_ofReal
      (fun _ h => CoefficientRankAtMost.map h Complex.ofRealHom) hT
  intro p hp
  have hvanish (U : I × (J × L) → ℂ) (hU : CoefficientRankAtMost U r) :
      MvPolynomial.eval U (MvPolynomial.map e.toRingHom p) = 0 := by
    let V : Tensor (AlgebraicClosure ℝ) I J L := fun i j k => e.symm (U (i, j, k))
    have hV : Tensor.RankAtMost V r :=
      upstream_rankAtMost_of_coefficientRankAtMost (hU.map e.symm.toRingHom)
    have hw := congrArg e.toRingHom (hp V hV)
    rw [tensorEval, MvPolynomial.map_eval, map_zero] at hw
    have heU : e.toRingHom ∘ (fun t : I × (J × L) => V t.1 t.2.1 t.2.2) = U := by
      funext t
      rcases t with ⟨i, j, k⟩
      exact e.apply_symm_apply (U (i, j, k))
    rwa [heU] at hw
  apply e.toRingHom.injective
  rw [map_zero, tensorEval, MvPolynomial.map_eval]
  have ht : e.toRingHom ∘
      (fun p : I × (J × L) => toAlgebraicClosure (fun i j k => T (i, j, k)) p.1 p.2.1 p.2.2) =
        fun t => (T t : ℂ) := by
    funext t
    change e (algebraMap ℝ (AlgebraicClosure ℝ) _) = _
    simp [e.commutes, Complex.coe_algebraMap]
  rw [ht]
  exact hc _ hvanish

/-- The original matrix product pairing maps to upstream's cyclic coefficients
after reversing the last factor's ordered pair. -/
theorem upstream_matrixProductPairing_geometricBorderRankAtMost {m n p r : ℕ}
    (h : TopologicalBorderRankAtMost
      (matrixProductPairing (K := ℝ) (m := m) (n := n) (p := p)) r) :
    GeometricBorderRankAtMost (matrixTensor ℝ n p m) r := by
  let σ := (Fin m × Fin n) × ((Fin n × Fin p) × (Fin p × Fin m))
  let reorder (T : TensorCoordinates m n p → ℝ) (t : σ) :=
    T (t.1, t.2.1, t.2.2.swap)
  let S : Set (σ → ℝ) := {T | CoefficientRankAtMost T r}
  have hc : Continuous reorder := continuous_pi (fun t => continuous_apply (t.1, t.2.1, t.2.2.swap))
  have hcl : IsClosed (reorder ⁻¹' closure S) := isClosed_closure.preimage hc
  have hs : {U | CoefficientRankAtMost U r} ⊆ reorder ⁻¹' closure S := by
    intro T hT
    change reorder T ∈ closure S
    apply subset_closure
    rcases hT with ⟨ι, s, a, b, c, hcard, hrank⟩
    exact ⟨ι, s, a, b, fun i z => c i z.swap, hcard,
      fun t => hrank (t.1, t.2.1, t.2.2.swap)⟩
  have hR : reorder (coefficientTensor
      (matrixProductPairing (K := ℝ) (m := m) (n := n) (p := p))) ∈ closure S :=
    hcl.closure_subset_iff.mpr hs (coefficientBorderRankAtMost_of_topologicalBorderRankAtMost h)
  have heq : matrixTensor ℝ n p m =
      (fun i j k => reorder (coefficientTensor
        (matrixProductPairing (K := ℝ) (m := m) (n := n) (p := p))) (i, j, k)) := by
    funext i j k
    change (if i.2 = j.1 ∧ j.2 = k.1 ∧ k.2 = i.1 then (1 : ℝ) else 0) =
      matrixProductPairing (matrixUnit i.1 i.2) (matrixUnit j.1 j.2) (matrixUnit k.2 k.1)
    rw [matrixProductPairing_matrixUnit]
    have he : (i.2 = j.1 ∧ j.2 = k.1 ∧ k.2 = i.1) ↔
        (i.1 = k.2 ∧ i.2 = j.1 ∧ j.2 = k.1) :=
      ⟨fun h' => ⟨h'.2.2.symm, h'.1, h'.2.1⟩, fun h' => ⟨h'.2.1, h'.2.2, h'.1.symm⟩⟩
    by_cases hm : i.2 = j.1 ∧ j.2 = k.1 ∧ k.2 = i.1
    · simp only [ite_eq_left hm, ite_eq_left (he.mp hm)]
    · simp only [ite_eq_right hm, ite_eq_right (mt he.mpr hm)]
  rw [heq]
  exact upstream_geometricBorderRankAtMost_of_realCoefficientBorderRankAtMost hR

#print axioms upstream_geometricBorderRankAtMost_of_realCoefficientBorderRankAtMost
#print axioms upstream_matrixProductPairing_geometricBorderRankAtMost

end MatrixComplexity.BilinearAlgorithms
