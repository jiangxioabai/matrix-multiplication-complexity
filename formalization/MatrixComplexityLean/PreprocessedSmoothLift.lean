import MatrixComplexityLean.ArithmeticLocalMixed
import MatrixComplexityLean.DeltaProgramReadouts

/-!
# The mixed rank argument for a fixed output projection

Cache-dependent constants are allowed arbitrary first derivatives in the
cache direction. Since they do not depend on the query direction, they
introduce no mixed terms. A fixed projection acts only on the output
factors of a decomposition, without consuming a rank budget.
-/

namespace MatrixComplexity.PreprocessedAttention

open MatrixProductVerification.AnalyticRank BilinearAlgorithms Filter
open scoped Topology

private theorem rankAtMost_project {I J H O : Type*} [Fintype H]
    (tensor : I × (J × H) → ℝ) (weight : O → H → ℝ) {r : ℕ}
    (hg : CoefficientRankAtMost tensor r) :
    CoefficientRankAtMost (fun e : I × (J × O) => ∑ h, weight e.2.2 h * tensor (e.1, e.2.1, h)) r := by
  obtain ⟨T, terms, a, b, c, hcard, htensor⟩ := hg
  refine ⟨T, terms, a, b, fun k o => ∑ h, weight o h * c k h, hcard, fun e => ?_⟩
  calc
    _ = ∑ h, ∑ k ∈ terms, weight e.2.2 h * (a k e.1 * b k e.2.1 * c k h) := by
      simp only [htensor, Finset.mul_sum]
    _ = ∑ k ∈ terms, ∑ h, weight e.2.2 h * (a k e.1 * b k e.2.1 * c k h) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun h _ => by ring)

private theorem projection_hasMixed {H : Type*} [Fintype H]
    (f : H → ℝ → ℝ → ℝ) (weight val dl dr dm : H → ℝ)
    (hjet : ∀ h, SliceJet (f h) (val h) (dl h) (dr h) (dm h)) :
    HasDerivAt (leftSlope fun s t => ∑ h, weight h * f h s t) (∑ h, weight h * dm h) 0 := by
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ h : H, DifferentiableAt ℝ (fun s => f h s t) 0 :=
    eventually_all.mpr (fun h => (hjet h).nearbyLeft)
  have hEq : (leftSlope fun s t => ∑ h, weight h * f h s t) =ᶠ[𝓝 0]
      (fun t => ∑ h, weight h * leftSlope (f h) t) := by
    filter_upwards [hnear] with t ht
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun h _ => ((ht h).hasDerivAt).const_mul (weight h))).deriv
  have hsum : HasDerivAt (fun t => ∑ h, weight h * leftSlope (f h) t) (∑ h, weight h * dm h) 0 :=
    HasDerivAt.fun_sum (fun h _ => (hjet h).mixed.const_mul (weight h))
  exact hsum.congr_of_eventuallyEq hEq

/-- The query slots are affine in the left parameter; the cache slots
may be arbitrary differentiable functions of the right parameter. -/
theorem query_cache_sliceJet {Q C : Type*} (q : Q → ℝ) (dq : Q → ℝ) (c dc : C → ℝ)
    (cache : ℝ → C → ℝ) (hzero : ∀ p, cache 0 p = c p)
    (hcache : ∀ p, HasDerivAt (fun t => cache t p) (dc p) 0) (x : Q ⊕ C) :
    SliceJet (fun s t => Sum.elim (fun j => q j + s * dq j) (cache t) x)
      (Sum.elim q c x) (Sum.elim dq 0 x) (Sum.elim 0 dc x) 0 := by
  cases x with
  | inl j => simpa using SliceJet.affine (q j) (dq j) 0
  | inr p =>
    change SliceJet (fun _ t => cache t p) (c p) 0 (dc p) 0
    have hz : leftSlope (fun _ t => cache t p) = (fun _ => (0 : ℝ)) := by
      funext t
      exact (hasDerivAt_const (0 : ℝ) (cache t p)).deriv
    refine ⟨hzero p, hasDerivAt_const _ _, hcache p, Eventually.of_forall (fun _ =>
      (hasDerivAt_const (0 : ℝ) _).differentiableAt), ?_⟩
    rw [hz]
    exact hasDerivAt_const _ _

/-- Mixed rank lifting for an actual arithmetic program and a fixed
linear projection, on the local query and cache slices of interest. -/
theorem projected_derivative_rank {X I J H O : Type*} [Fintype H] {n : ℕ}
    (P : Program X n) (base : X → ℝ) (left : X → I → ℝ) (right : X → J → ℝ)
    (ports : H → Fin n) (weight : O → H → ℝ)
    (curve : I → J → ℝ → ℝ → X → ℝ) (hreg : P.StandardRegularAt base)
    (hinput : ∀ i j x, SliceJet (fun s t => curve i j s t x) (base x) (left x i) (right x j) 0)
    : CoefficientRankAtMost (fun e : I × J × O =>
      deriv (leftSlope (fun s t => ∑ h, weight e.2.2 h *
        P.eval (curve e.1 e.2.1 s t) (ports h))) 0) (2 * P.nonlinearCount) := by
  let tensor := fun e : I × J × O =>
    deriv (leftSlope (fun s t => ∑ h, weight e.2.2 h *
      P.eval (curve e.1 e.2.1 s t) (ports h))) 0
  let bank (e : I × (J × H)) := (P.evalJet base left right (ports e.2.2)).mixed e.1 e.2.1
  have hbank : CoefficientRankAtMost bank (2 * P.nonlinearCount) :=
    coefficientRankAtMost_mixedJet_twice_nonlinearCount P base left right ports
  have hRank := rankAtMost_project bank weight hbank
  have heq (e : I × (J × O)) : (∑ h, weight e.2.2 h * bank (e.1, e.2.1, h)) = tensor e := by
    let f (h : H) (s t : ℝ) := P.eval (curve e.1 e.2.1 s t) (ports h)
    let jet (h : H) := P.evalJet base left right (ports h)
    have hjet (h : H) : SliceJet (f h) (jet h).value ((jet h).left e.1) ((jet h).right e.2.1)
        ((jet h).mixed e.1 e.2.1) :=
      P.evalJet_realizes_curves base left right e.1 e.2.1 (curve e.1 e.2.1) (hinput e.1 e.2.1)
        (P.hasDerivativeDataAt_of_standardRegularAt base hreg) (ports h)
    have hmixed := (projection_hasMixed f (weight e.2.2) (fun h => (jet h).value)
      (fun h => (jet h).left e.1) (fun h => (jet h).right e.2.1) (fun h => (jet h).mixed e.1 e.2.1) hjet).deriv
    exact hmixed.symm
  rwa [funext heq] at hRank

theorem projected_program_mixed_rank {X I J H O : Type*} [Fintype H] {n : ℕ}
    (P : Program X n) (base : X → ℝ) (left : X → I → ℝ) (right : X → J → ℝ)
    (ports : H → Fin n) (weight : O → H → ℝ)
    (curve : I → J → ℝ → ℝ → X → ℝ) (hreg : P.StandardRegularAt base)
    (hinput : ∀ i j x, SliceJet (fun s t => curve i j s t x) (base x) (left x i) (right x j) 0)
    (offset : I × (J × O) → ℝ → ℝ) (slope tensor : I × (J × O) → ℝ)
    (hformula : ∀ e : I × (J × O),
      (fun p : ℝ × ℝ => ∑ h, weight e.2.2 h * P.eval (curve e.1 e.2.1 p.1 p.2) (ports h))
        =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] (fun p => offset e p.2 + p.1 * (slope e + p.2 * tensor e))) :
    CoefficientRankAtMost tensor (2 * P.nonlinearCount) := by
  have h := projected_derivative_rank P base left right ports weight curve hreg hinput
  have heq := fun e => mixedDerivative_eq_coefficient_of_local_formula
    (fun s t => ∑ a, weight e.2.2 a * P.eval (curve e.1 e.2.1 s t) (ports a))
    (offset e) (slope e) (tensor e) (hformula e)
  rwa [funext heq] at h

end MatrixComplexity.PreprocessedAttention
