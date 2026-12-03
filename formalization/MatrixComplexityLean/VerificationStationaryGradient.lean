import MatrixComplexityLean.VerificationReverseGradient
import MatrixComplexityLean.VerificationTiltDerivatives

/-!
# Stationarity in the claimed-product coordinates

The ambient program sees both inputs and the claimed output. Restricting its
potential to the claimed output coordinates gives the gradient used in the
stationarity equation for a tilted minimum.
-/

noncomputable section

namespace MatrixComplexity.MatrixProductVerification

open AnalyticRank ReverseChain Set

variable {A L : Type*}

/-- Insert the problem input while keeping the claim coordinates zero. -/
def inputEmbed : (A → ℝ) →L[ℝ] ((A ⊕ L) → ℝ) :=
  ContinuousLinearMap.pi fun
    | .inl i => ContinuousLinearMap.proj i
    | .inr _ => 0

/-- Insert the claim coordinates while keeping the problem input zero. -/
def claimEmbed : (L → ℝ) →L[ℝ] ((A ⊕ L) → ℝ) :=
  ContinuousLinearMap.pi fun
    | .inl _ => 0
    | .inr k => ContinuousLinearMap.proj k

@[simp] theorem claimEmbed_inl (z : L → ℝ) (i : A) : claimEmbed z (.inl i) = 0 := rfl

@[simp] theorem claimEmbed_inr (z : L → ℝ) (k : L) :
    claimEmbed (A := A) z (.inr k) = z k := rfl

@[simp] theorem inputEmbed_inl (x : A → ℝ) (i : A) :
    inputEmbed (L := L) x (.inl i) = x i := rfl

@[simp] theorem inputEmbed_inr (x : A → ℝ) (k : L) : inputEmbed x (.inr k) = 0 := rfl

private noncomputable def tiltFunctional [Fintype L] (v : L → ℝ) : (L → ℝ) →L[ℝ] ℝ :=
  ∑ k, v k • ContinuousLinearMap.proj k

private theorem tiltFunctional_apply [Fintype L] (v z : L → ℝ) :
    tiltFunctional v z = dot v z := by
  classical
  have hsum (S : Finset L) :
      (∑ k ∈ S, v k • (ContinuousLinearMap.proj k : (L → ℝ) →L[ℝ] ℝ)) z =
      ∑ k ∈ S, v k * z k := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert k S hk ih =>
      simp [Finset.sum_insert hk, ih, smul_apply, smul_eq_mul]
  exact hsum Finset.univ

private theorem dot_single [Fintype L] [DecidableEq L] (v : L → ℝ) (k : L) :
    dot v (Pi.single k 1) = v k := by
  unfold dot
  rw [Fintype.sum_eq_single k]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

/-- At an interior tilted minimum, the claimed-output coordinates of the
gradient computed by the reverse pass equal the scaled tilt vector. -/
theorem claimGradient_eq_smul_of_tilted_minimum [Fintype A] [Fintype L]
    [DecidableEq (A ⊕ L)] {n : ℕ} (P : Program (A ⊕ L) n) (tests : List (Fin n × Fin n))
    (x : A → ℝ) (v : L → ℝ) (t : ℝ) {K : Set (L → ℝ)} {z : L → ℝ}
    (hinterior : z ∈ interior K) (hreg : P.StandardRegularAt (inputEmbed x + claimEmbed z))
    (hmin : IsMinOn (fun w => P.equalityPotential tests (inputEmbed x + claimEmbed w) -
      t * dot v w) K z) :
    (fun k => P.equalityGradient tests (inputEmbed x + claimEmbed z) (.inr k)) = t • v := by
  classical
  let base := inputEmbed (L := L) x + claimEmbed (A := A) z
  let D := fderiv ℝ (P.equalityPotential tests) base
  have hp : HasFDerivAt (P.equalityPotential tests) D base :=
    (P.contDiffAt_equalityPotential (order := 1) tests base hreg).differentiableAt_one.hasFDerivAt
  have hline : HasFDerivAt (fun w => inputEmbed x + claimEmbed w) claimEmbed z :=
    claimEmbed.hasFDerivAt.const_add (inputEmbed x)
  have hg : HasFDerivAt (fun w => P.equalityPotential tests (inputEmbed x + claimEmbed w))
      (D.comp claimEmbed) z := by
    have hcomp := HasFDerivAt.comp z hp hline
    first
    | exact hcomp
    | convert! hcomp using 1 <;> rfl
  have hmin' : IsMinOn (fun w => P.equalityPotential tests (inputEmbed x + claimEmbed w) -
      t * tiltFunctional v w) K z := by simpa only [tiltFunctional_apply] using hmin
  have htilt := derivative_eq_tilt_at_interior_minimum hinterior hg (tiltFunctional v) t hmin'
  funext k
  let direction : L → ℝ := Pi.single k 1
  have hh := DFunLike.congr_fun htilt direction
  change D (claimEmbed direction) = t * tiltFunctional v direction at hh
  rw [tiltFunctional_apply, dot_single] at hh
  change fderiv ℝ (P.equalityPotential tests) base (claimEmbed direction) = t * v k at hh
  rw [P.fderiv_equalityPotential_apply tests base _ hreg] at hh
  have hdot : dot (P.equalityGradient tests base) (claimEmbed direction) =
      dot (fun j => P.equalityGradient tests base (.inr j)) direction := by
    simp [dot, Fintype.sum_sum_type]
  rw [hdot, dot_single] at hh
  exact hh

end MatrixComplexity.MatrixProductVerification
