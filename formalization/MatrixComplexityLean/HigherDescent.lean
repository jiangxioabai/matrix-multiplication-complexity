import MatrixComplexityLean.RidgeRealPower
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Descent of exact rank over real field extensions by the Nullstellensatz -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open MvPolynomial

/-- A finite family of polynomial equations solvable in a field extension
of the reals has a complex solution. No topology or density is used. -/
theorem specialize [Finite I] (v : I → K) :
    ∃ y : I → ℂ, ∀ p : MvPolynomial I ℝ, aeval v p = 0 → aeval y p = 0 := by
  let T := (aeval (R:=ℝ) v).toRingHom
  obtain ⟨m,hm,h⟩ := Ideal.exists_le_maximal (RingHom.ker T) (RingHom.ker_ne_top T)
  obtain ⟨y,hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hm
  refine ⟨y,?_⟩
  intro p hp
  rw [hy] at h
  exact h (show p ∈ RingHom.ker T from hp) y rfl

theorem descend [Fintype I] [Fintype J] [Fintype L]
    (f : I × J × L → ℝ) (h : CoefficientRankAtMost (fun e => algebraMap ℝ K (f e)) s) :
    CoefficientRankAtMost f (4*s) := by
  obtain ⟨ι,R,u,v,w,hr,he⟩ := h
  obtain ⟨a,b,c,h⟩ := exists_fin_rank_terms_of_card_le R hr u v w
  let V := Fin s × (I ⊕ J ⊕ L)
  let x : V → K := fun r => Sum.elim (a r.1) (Sum.elim (b r.1) (c r.1)) r.2
  obtain ⟨y,hy⟩ := specialize x
  have hc : CoefficientRankAtMost (fun e => (f e:ℂ)) s := by
    refine ⟨Fin s,Finset.univ,fun t i => y (t,.inl i),fun t j => y (t,.inr (.inl j)),
      fun t l => y (t,.inr (.inr l)),by simp,?_⟩
    rintro ⟨i,j,l⟩
    let p : MvPolynomial V ℝ := C (f (i,j,l)) - ∑ t : Fin s,
      MvPolynomial.X (t,.inl i) * MvPolynomial.X (t,.inr (.inl j)) * MvPolynomial.X (t,.inr (.inr l))
    have hz : aeval x p = 0 := by
      simp only [p,map_sub,map_sum,map_mul,aeval_C,aeval_X,x,Sum.elim_inl,Sum.elim_inr]
      exact sub_eq_zero.mpr ((he (i,j,l)).trans (h i j l))
    simpa only [p,map_sub,map_sum,map_mul,aeval_C,aeval_X,sub_eq_zero] using! hy p hz
  simpa using RidgePrediction.take_real hc

end MatrixComplexity.TensorAttention
