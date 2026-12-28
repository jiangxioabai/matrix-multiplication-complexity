import MatrixComplexityLean.VerificationAnalyticRank
import MatrixComplexityLean.VerificationBorderLimit
import MatrixComplexityLean.VerificationArithmeticPaths
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Instances.Matrix

/-!
# Weighted gate rank and the translated-orthant limit

The mixed derivatives of all registers share the same rank bound. Taking
differences of comparison registers, dividing by fixed test values, and
applying the inverse Jacobian with the slack weights are linear maps on
the output coordinates. The latter sends the mixed tests to a sequence
converging to the target tensor.
-/

noncomputable section

namespace MatrixComplexity.BatchedTop1

open Filter Set BilinearAlgorithms MatrixProductVerification MatrixProductVerification.AnalyticRank
open scoped BigOperators Topology Matrix

variable {X I J L : Type*}

private def scaledTestRead {n : ℕ} (test : L → PathTest n) (normalization : L → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (L → ℝ) where
  toFun v k := ((test k).difference v) / normalization k
  map_add' v w := by
    funext k
    simp only [PathTest.difference, Pi.add_apply, div_eq_mul_inv]
    ring
  map_smul' c v := by
    funext k
    simp only [PathTest.difference, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, div_eq_mul_inv]
    ring

/-- The normalized mixed differences of any selected tests have the same
rank bound as the bank of actual register derivatives. -/
theorem coefficientRankAtMost_normalizedTests_of_rank {n : ℕ} (P : Program X n)
    (base : X → ℝ) (left : X → I → ℝ) (right : X → J → ℝ) (test : L → PathTest n)
    (normalization : L → ℝ) (hregular : P.StandardRegularAt base)
    {r : ℕ} (hr : CoefficientRankAtMost
      (fun e : I × (J × Fin n) => (P.evalJet base left right e.2.2).mixed e.1 e.2.1) r) :
    CoefficientRankAtMost (fun e : I × (J × L) => deriv (leftSlope fun a b =>
      (test e.2.2).difference (P.eval (fun x => base x + a * left x e.1 + b * right x e.2.1)) /
        normalization e.2.2) 0) r := by
  have hrank := coefficientRankAtMost_outputLinear
    hr
    (scaledTestRead test normalization)
  convert hrank using 1
  funext e
  obtain ⟨i, j, k⟩ := e
  have hdata := P.hasDerivativeDataAt_of_standardRegularAt base hregular
  have hleft := P.evalJet_realizes base left right i j hdata (test k).left
  have hright := P.evalJet_realizes base left right i j hdata (test k).right
  have hdiff := (hleft.sub hright).mixed.deriv
  have hscaled : leftSlope (fun a b =>
      (test k).difference (P.eval (fun x => base x + a * left x i + b * right x j)) / normalization k) =
      fun b => leftSlope (fun a b =>
        (test k).difference (P.eval (fun x => base x + a * left x i + b * right x j))) b /
          normalization k := by
    funext b
    unfold leftSlope
    exact deriv_div_const _
  rw [hscaled, deriv_div_const]
  change deriv (leftSlope fun a b => (test k).difference
    (P.eval (fun x => base x + a * left x i + b * right x j))) 0 / normalization k = _
  rw [show deriv (leftSlope fun a b => (test k).difference
    (P.eval (fun x => base x + a * left x i + b * right x j))) 0 =
      (P.evalJet base left right (test k).left).mixed i j -
        (P.evalJet base left right (test k).right).mixed i j from hdiff] <;> rfl

theorem coefficientRankAtMost_normalizedTests_mixed {n : ℕ} (P : Program X n)
    (base : X → ℝ) (left : X → I → ℝ) (right : X → J → ℝ) (test : L → PathTest n)
    (normalization : L → ℝ) (hregular : P.StandardRegularAt base) :
    CoefficientRankAtMost (fun e : I × (J × L) => deriv (leftSlope fun a b =>
      (test e.2.2).difference (P.eval (fun x => base x + a * left x e.1 + b * right x e.2.1)) /
        normalization e.2.2) 0) (2 * P.nonlinearCount) := by
  exact coefficientRankAtMost_normalizedTests_of_rank P base left right test normalization hregular
    (coefficientRankAtMost_mixedJet_twice_nonlinearCount P base left right (id : Fin n → Fin n))

variable [Fintype L] [DecidableEq L]

/-- If `P = B - J D⁻¹ Q`, the weighted rank bound for `P` passes to `Q`
in the Euclidean closure. Only the bounded term `B` and the inverse
Jacobian need finite limits as the slack goes to zero. -/
theorem mem_rankClosure_of_normalized_mixed_relation
    {T : Type*} {l : Filter T} [l.NeBot] (Q : I × (J × L) → ℝ) (rank : ℕ)
    (P B : T → I × (J × L) → ℝ) (jacobian : T → Matrix L L ℝ) (slack : T → L → ℝ)
    (B₀ : I × (J × L) → ℝ) (inverseLimit : Matrix L L ℝ)
    (hB : Tendsto B l (𝓝 B₀)) (hinverse : Tendsto (fun t => (jacobian t)⁻¹) l (𝓝 inverseLimit))
    (hslack : Tendsto slack l (𝓝 (0 : L → ℝ)))
    (heventual : ∀ᶠ t in l, (jacobian t).det ≠ 0 ∧ (∀ k, slack t k ≠ 0) ∧
      CoefficientRankAtMost (P t) rank ∧ ∀ i j,
        (fun k => P t (i,j,k)) = (fun k => B t (i,j,k)) -
          jacobian t *ᵥ (fun k => Q (i,j,k) / slack t k)) :
    Q ∈ closure {M | CoefficientRankAtMost M rank} := by
  let approximation (t : T) (e : I × (J × L)) := Q e - slack t e.2.2 *
    (((jacobian t)⁻¹) *ᵥ (fun k => B t (e.1, e.2.1, k))) e.2.2
  have hlimit : Tendsto approximation l (𝓝 Q) := by
    refine tendsto_pi_nhds.mpr fun e => ?_
    obtain ⟨i, j, k⟩ := e
    have hweighted : Tendsto (fun t => (((jacobian t)⁻¹) *ᵥ (fun z => B t (i,j,z))) k) l
        (𝓝 ((inverseLimit *ᵥ (fun z => B₀ (i,j,z))) k)) := by
      simp only [Matrix.mulVec_apply_eq_sum]
      exact tendsto_finsetSum Finset.univ fun z _ =>
        ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hinverse k) z)).mul (tendsto_pi_nhds.mp hB (i,j,z))
    have hzero : Tendsto (fun t => slack t k) l (𝓝 0) := tendsto_pi_nhds.mp hslack k
    simpa only [approximation, zero_mul, sub_zero] using
      (tendsto_const_nhds (x := Q (i,j,k))).sub (hzero.mul hweighted)
  refine mem_closure_of_tendsto hlimit ?_
  filter_upwards [heventual] with t ht
  obtain ⟨hdet, hslackNe, hrank, heq⟩ := ht
  let post := -((Matrix.diagonal (slack t) * (jacobian t)⁻¹).mulVecLin)
  have hrank_post := coefficientRankAtMost_outputLinear hrank post
  have hrecover : (fun e : I × (J × L) => post (fun z => P t (e.1, e.2.1, z)) e.2.2) = approximation t := by
    funext e
    obtain ⟨i, j, k⟩ := e
    have hinvP : (jacobian t)⁻¹ *ᵥ (fun z => P t (i,j,z)) =
        ((jacobian t)⁻¹ *ᵥ (fun z => B t (i,j,z))) - (fun z => Q (i,j,z) / slack t z) := by
      rw [heq i j, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
    simp only [post, LinearMap.neg_apply, Pi.neg_apply, Matrix.mulVecLin_apply,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, hinvP, Pi.sub_apply, approximation]
    field_simp [hslackNe k] <;> ring
  exact hrecover ▸ hrank_post

end MatrixComplexity.BatchedTop1
