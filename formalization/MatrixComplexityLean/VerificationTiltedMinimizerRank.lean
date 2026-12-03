import MatrixComplexityLean.VerificationStationaryGradient
import MatrixComplexityLean.VerificationTiltedRank

/-!
# The local rank bound for tilted minimizers

An interior minimizer satisfies the equality-gradient equation. Smooth
dependence on the entire tilt vector makes the output block invertible.
The gradient circuit then bounds the mixed rank of the selected output.
-/

namespace MatrixComplexity.MatrixProductVerification

open AnalyticRank BilinearAlgorithms Filter ReverseChain Set
open scoped ContDiff Topology

variable {A L I J : Type*} [Fintype A] [Fintype L]

/-- The local facts about the minimizer used in the stationarity proof. -/
def IsRegularTiltedMinimum {n : ℕ} (P : Program (A ⊕ L) n)
    (tests : List (Fin n × Fin n)) (K : Set (L → ℝ))
    (x : A → ℝ) (v : L → ℝ) (t : ℝ) (z : L → ℝ) : Prop :=
  z ∈ interior K ∧ P.StandardRegularAt (inputEmbed x + claimEmbed z) ∧
    IsMinOn (fun w => P.equalityPotential tests (inputEmbed x + claimEmbed w) -
      t * dot v w) K z

/-- At any positive-tilt smooth point the selected minimizer has mixed
coefficient rank at most six times the number of nonlinear gates in the
frozen arithmetic program. -/
theorem coefficientRankAtMost_tiltedMinimizer_hessian {n : ℕ} (P : Program (A ⊕ L) n)
    (tests : List (Fin n × Fin n)) (K : Set (L → ℝ)) (x : A → ℝ) (v : L → ℝ)
    (t : ℝ) (ht : t ≠ 0)
    (selection : (A → ℝ) → (L → ℝ) → L → ℝ)
    (left : I → A → ℝ) (right : J → A → ℝ)
    (hmin : ∀ᶠ p : (A → ℝ) × (L → ℝ) in 𝓝 (x, v),
      IsRegularTiltedMinimum P tests K p.1 p.2 t (selection p.1 p.2))
    (hsmooth : ∀ᶠ w in 𝓝 x,
      ContDiffAt ℝ ((1 : ℕ∞ω) + 1) (fun input => selection input v) w)
    (htilt : DifferentiableAt ℝ (selection x) v) :
    CoefficientRankAtMost (fun e : I × (J × L) =>
      (fderiv ℝ (fderiv ℝ (fun input => selection input v)) x)
        (right e.2.1) (left e.1) e.2.2) (6 * P.nonlinearCount) := by
  classical
  let G : ((A ⊕ L) → ℝ) → L → ℝ :=
    fun values k => P.equalityGradient tests values (.inr k)
  let base := inputEmbed (L := L) x + claimEmbed (A := A) (selection x v)
  have hreg : P.StandardRegularAt base := hmin.self_of_nhds.2.1
  have hstat : ∀ᶠ p : (A → ℝ) × (L → ℝ) in 𝓝 (x, v),
      G (inputEmbed p.1 + claimEmbed (selection p.1 p.2)) = t • p.2 :=
    hmin.mono fun p hp =>
      claimGradient_eq_smul_of_tilted_minimum P tests p.1 p.2 t hp.1 hp.2.1 hp.2.2
  have hlocalX : Tendsto (fun w : A → ℝ => (w, v)) (𝓝 x) (𝓝 (x, v)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hlocalV : Tendsto (fun w : L → ℝ => (x, w)) (𝓝 v) (𝓝 (x, v)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hG : HasFDerivAt G (fderiv ℝ G base) base :=
    ContDiffAt.differentiableAt_one
      (P.contDiffAt_equalityGradient_outputs (order := 1) tests (Sum.inr : L → A ⊕ L) base hreg)
        |>.hasFDerivAt
  have hblock := outputBlock_bijective_of_tilt_family G claimEmbed (inputEmbed x) (selection x)
    v hG htilt.hasFDerivAt ht (hlocalV.eventually hstat)
  exact coefficientRankAtMost_smooth_selection_hessian P tests Sum.inr inputEmbed claimEmbed
    (fun input => selection input v) x left right (t • v) hsmooth hreg
    (hlocalX.eventually hstat) hblock

end MatrixComplexity.MatrixProductVerification
