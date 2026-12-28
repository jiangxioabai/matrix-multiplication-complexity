import MatrixComplexityLean.RidgeResidue
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Specializing a rank decomposition without specializing its factors -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]


open MvPolynomial

def Border (t : Cube I J L ℂ) (r : ℕ) : Prop :=
  InZariskiClosure {u | CoefficientRankAtMost u r} t

theorem Border.mono {t : Cube I J L ℂ} {r s : ℕ} (h : Border t r) (he : r ≤ s) :
    Border t s := by
  intro p hp
  apply h
  rintro u ⟨ι,v,a,b,c,hv,hu⟩
  exact hp u ⟨ι,v,a,b,c,hv.trans he,hu⟩

theorem substitute {α β : Type} (f : α → MvPolynomial β ℂ)
    {R : Type} [CommSemiring R] [Algebra ℂ R] (u : β → R) (p : MvPolynomial α ℂ) :
    aeval u (aeval f p) = aeval (fun i => aeval u (f i)) p := by
  apply p.induction_on
  · intro x; rw [aeval_C,AlgHom.commutes,aeval_C]
  · intro _ _ h k; rw [map_add,map_add,map_add,h,k]
  · intro _ i h; rw [map_mul,map_mul,map_mul,h,aeval_X,aeval_X]

theorem sub_eval {α β : Type} (f : α → MvPolynomial β ℂ)
    (u : β → ℂ) (p : MvPolynomial α ℂ) :
    eval u (aeval f p) = eval (fun i => eval u (f i)) p := by
  simpa only [aeval_eq_eval] using substitute f u p

variable [Algebra ℂ K]

theorem rank_extension {r : ℕ} {T : Cube I J L K} (h : CoefficientRankAtMost T r)
    (p : MvPolynomial (I × J × L) ℂ)
    (hp : ∀ u : Cube I J L ℂ, CoefficientRankAtMost u r → eval u p = 0) :
    aeval T p = 0 := by
  obtain ⟨ι,s,a,b,c,hs,ht⟩ := h
  let F : I × J × L → MvPolynomial (ι × (I ⊕ J ⊕ L)) ℂ :=
    fun e => ∑ v ∈ s, MvPolynomial.X (v,.inl e.1) *
      MvPolynomial.X (v,.inr (.inl e.2.1)) * MvPolynomial.X (v,.inr (.inr e.2.2))
  have hzero : aeval F p = 0 := by
    apply MvPolynomial.funext
    intro u
    rw [sub_eval,map_zero]
    apply hp
    refine ⟨ι,s,fun v i => u (v,.inl i),fun v j => u (v,.inr (.inl j)),
      fun v l => u (v,.inr (.inr l)),hs,?_⟩
    intro e
    simp [F]
  let u : ι × (I ⊕ J ⊕ L) → K := fun e => Sum.elim (a e.1) (Sum.elim (b e.1) (c e.1)) e.2
  have he : (fun e => aeval u (F e)) = T := by
    funext e
    simp [F,u,ht e]
  rw [← he,← substitute,hzero,map_zero]

theorem Place.poly {M : Place K} {ι : Type} {x : ι → K} {y : ι → ℂ}
    (h : ∀ i, M.At (x i) (algebraMap ℂ K (y i))) (p : MvPolynomial ι ℂ) :
    M.At (aeval x p) (algebraMap ℂ K (eval y p)) := by
  apply p.induction_on
  · intro c; rw [aeval_C,eval_C]; exact M.scalar c
  · intro _ _ f g; rw [map_add,map_add,map_add]; exact f.add g
  · intro _ i f; rw [map_mul,map_mul,map_mul,aeval_X,eval_X]; exact f.mul (h i)

theorem residual_border {M : Place K} {r : ℕ} {T : Cube I J L K} (h : CoefficientRankAtMost T r)
    {t : Cube I J L ℂ} (hr : ∀ i, M.At (T i) (algebraMap ℂ K (t i))) : Border t r := by
  intro p hp
  have ha := Place.poly hr p
  rw [rank_extension h p hp] at ha
  exact (map_eq_zero_iff _ (algebraMap ℂ K).injective).mp (M.unique ha M.zero)

end MatrixComplexity.RidgePrediction
