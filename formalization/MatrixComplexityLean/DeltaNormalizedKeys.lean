import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized keys for the delta-rule restriction

Section 5.2 of *The Arithmetic Complexity of Batched Delta-Rule Readouts*
perturbs a coordinate key in a direction supported on disjoint auxiliary
coordinates, and then normalizes it to a fixed norm. We verify the exact norm
promise and the constant and linear terms of its homogeneous state transition.
-/

namespace MatrixComplexity.DeltaRule

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinate vector used as a source or readout key at the base point. -/
def coordinateVector (r i : ι) : ℝ := if i = r then 1 else 0

/-- The squared denominator in normalization of `eᵣ + z w`, for `w r = 0`. -/
noncomputable def keyRadicand (w : ι → ℝ) (z : ℝ) : ℝ :=
  1 + z ^ 2 * ∑ i, w i ^ 2

omit [DecidableEq ι] in
theorem keyRadicand_pos (w : ι → ℝ) (z : ℝ) : 0 < keyRadicand w z := by
  unfold keyRadicand
  positivity

/-- A coordinate of the curve of normalized keys. It is defined for every
real parameter, since the denominator is strictly positive. -/
noncomputable def normalizedKey (η : ℝ) (r : ι) (w : ι → ℝ) (z : ℝ) (i : ι) : ℝ :=
  η * (coordinateVector r i + z * w i) / Real.sqrt (keyRadicand w z)

@[simp] theorem normalizedKey_zero (η : ℝ) (r : ι) (w : ι → ℝ) (i : ι) :
    normalizedKey η r w 0 i = η * coordinateVector r i := by
  simp [normalizedKey, keyRadicand]

private theorem sum_unscaledKey_sq (r : ι) (w : ι → ℝ) (hw : w r = 0) (z : ℝ) :
    (∑ i, (coordinateVector r i + z * w i) ^ 2) = keyRadicand w z := by
  have hterm (i : ι) : (coordinateVector r i + z * w i) ^ 2 =
      coordinateVector r i ^ 2 + (2 * z) * (coordinateVector r i * w i) +
        z ^ 2 * w i ^ 2 := by ring
  have hunit (i : ι) : coordinateVector r i ^ 2 = if i = r then (1 : ℝ) else 0 := by
    by_cases hi : i = r <;> simp [coordinateVector, hi]
  have hcross (i : ι) : coordinateVector r i * w i = 0 := by
    by_cases hi : i = r <;> simp [coordinateVector, hi, hw]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [hunit, hcross, keyRadicand]

/-- The radicand gives the norm of the unnormalized perturbation. -/
theorem unscaledKey_norm_eq_sqrt (r : ι) (w : ι → ℝ) (hw : w r = 0) (z : ℝ) :
    ‖(WithLp.toLp 2 (fun i => coordinateVector r i + z * w i) : EuclideanSpace ℝ ι)‖ =
      Real.sqrt (keyRadicand w z) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (keyRadicand_pos w z).le]
  exact sum_unscaledKey_sq r w hw z

/-- For every real perturbation parameter, the key lies on the promised sphere. -/
theorem normalizedKey_norm (η : ℝ) (hη : 0 ≤ η) (r : ι) (w : ι → ℝ) (hw : w r = 0)
    (z : ℝ) : ‖(WithLp.toLp 2 (normalizedKey η r w z) : EuclideanSpace ℝ ι)‖ = η := by
  apply (sq_eq_sq₀ (norm_nonneg _) hη).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ i, (normalizedKey η r w z i) ^ 2) = η ^ 2
  simp only [normalizedKey, div_pow, mul_pow, Real.sq_sqrt (keyRadicand_pos w z).le,
    ← Finset.sum_div, ← Finset.mul_sum, sum_unscaledKey_sq r w hw z]
  exact mul_div_cancel_right₀ _ (keyRadicand_pos w z).ne'

/-- Normalizing the key does not alter its linear perturbation, apart from
the desired constant scale `η`. -/
theorem normalizedKey_hasDerivAt_zero (η : ℝ) (r : ι) (w : ι → ℝ) (i : ι) :
    HasDerivAt (fun z => normalizedKey η r w z i) (η * w i) 0 := by
  have hradicand : HasDerivAt (keyRadicand w) 0 0 := by
    have hp : HasDerivAt (fun z : ℝ => z ^ 2 * ∑ k, w k ^ 2) 0 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (∑ k, w k ^ 2)
    exact HasDerivAt.const_add 1 hp
  have hsqrt : HasDerivAt (fun z => Real.sqrt (keyRadicand w z)) 0 0 := by
    simpa only [zero_div] using hradicand.sqrt (keyRadicand_pos w 0).ne'
  have hnum : HasDerivAt (fun z => η * (coordinateVector r i + z * w i)) (η * w i) 0 := by
    have hl : HasDerivAt (fun z : ℝ => z * w i) (w i) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (w i)
    exact (HasDerivAt.const_add (coordinateVector r i) hl).const_mul η
  simpa [normalizedKey, keyRadicand] using hnum.fun_div hsqrt (by simp [keyRadicand])

/-- Entry of the homogeneous state transition `I - β k kᵀ` for a normalized key. -/
noncomputable def normalizedKeyTransition (β η : ℝ) (r : ι) (w : ι → ℝ)
    (z : ℝ) (i j : ι) : ℝ :=
  (if i = j then 1 else 0) - β * (normalizedKey η r w z i * normalizedKey η r w z j)

/-- The two normalized key factors combine into the rational transition used
to compute the expansion modulo the square of the perturbation parameter. -/
theorem normalizedKeyTransition_eq_rational (β η : ℝ) (r : ι) (w : ι → ℝ)
    (z : ℝ) (i j : ι) :
    normalizedKeyTransition β η r w z i j =
      (if i = j then 1 else 0) - (β * η ^ 2) *
        ((coordinateVector r i + z * w i) * (coordinateVector r j + z * w j)) /
          keyRadicand w z := by
  unfold normalizedKeyTransition normalizedKey
  rw [div_mul_div_comm, ← pow_two (Real.sqrt _), Real.sq_sqrt (keyRadicand_pos w z).le,
    ← mul_div_assoc]
  ring

/-- At the base point the transition scales exactly the distinguished row. -/
theorem normalizedKeyTransition_zero (β η : ℝ) (r : ι) (w : ι → ℝ) (i j : ι) :
    normalizedKeyTransition β η r w 0 i j =
      if i = j then (if i = r then 1 - β * η ^ 2 else 1) else 0 := by
  by_cases hij : i = j
  · subst j
    by_cases hir : i = r <;> simp [normalizedKeyTransition, coordinateVector, hir, pow_two]
  · by_cases hir : i = r
    · subst i
      simp [normalizedKeyTransition, coordinateVector, hij, Ne.symm hij]
    · simp [normalizedKeyTransition, coordinateVector, hij, hir]

/-- The linear transition coefficient in the paper is the sum of the two
rank-one terms `-βη² (eᵣwᵀ + weᵣᵀ)`. -/
theorem normalizedKeyTransition_hasDerivAt_zero (β η : ℝ) (r : ι) (w : ι → ℝ) (i j : ι) :
    HasDerivAt (fun z => normalizedKeyTransition β η r w z i j)
      (-(β * η ^ 2) * (coordinateVector r i * w j + w i * coordinateVector r j)) 0 := by
  have hprod := (normalizedKey_hasDerivAt_zero η r w i).mul
    (normalizedKey_hasDerivAt_zero η r w j)
  have htransition := HasDerivAt.const_sub (if i = j then (1 : ℝ) else 0) (hprod.const_mul β)
  simp only [normalizedKey_zero] at htransition
  have hcoefficient :
      -(β * (η * w i * (η * coordinateVector r j) + η * coordinateVector r i * (η * w j))) =
        -(β * η ^ 2) * (coordinateVector r i * w j + w i * coordinateVector r j) := by ring
  rw [hcoefficient] at htransition
  simpa only [normalizedKeyTransition, Pi.mul_apply] using htransition

/-- An exact expansion with a remainder divisible by `z²`, valid on the
entire real curve. This is the algebraic form of the paper's truncation. -/
theorem normalizedKeyTransition_first_order_expansion (β η : ℝ) (r : ι) (w : ι → ℝ)
    (z : ℝ) (i j : ι) :
    let α := β * η ^ 2
    let E := coordinateVector r i * coordinateVector r j
    let C := coordinateVector r i * w j + w i * coordinateVector r j
    let Q := ∑ k, w k ^ 2
    normalizedKeyTransition β η r w z i j =
      normalizedKeyTransition β η r w 0 i j - z * α * C +
        z ^ 2 * (α * (Q * (E + z * C) - w i * w j) / keyRadicand w z) := by
  dsimp only
  rw [normalizedKeyTransition_eq_rational β η r w z i j,
    normalizedKeyTransition_eq_rational β η r w 0 i j]
  have hden : 1 + z ^ 2 * ∑ k, w k ^ 2 ≠ 0 := (keyRadicand_pos w z).ne'
  simp only [keyRadicand, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, add_zero, div_one]
  field_simp [hden]
  ring

/-- The base transition on a fixed state column is the diagonal row scaling
in the coefficient recurrence. -/
theorem normalizedKeyTransition_state_zero (β η : ℝ) (r : ι) (w state : ι → ℝ) (i : ι) :
    (∑ j, normalizedKeyTransition β η r w 0 i j * state j) =
      (if i = r then 1 - β * η ^ 2 else 1) * state i := by
  simp_rw [normalizedKeyTransition_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

/-- The derivative of the transition on a fixed state column is the
perturbation action in the coefficient recurrence. -/
theorem normalizedKeyTransition_state_hasDerivAt_zero (β η : ℝ) (r : ι)
    (w state : ι → ℝ) (i : ι) :
    HasDerivAt (fun z => ∑ j, normalizedKeyTransition β η r w z i j * state j)
      (-(β * η ^ 2) * ((if i = r then ∑ j, w j * state j else 0) + w i * state r))
      0 := by
  have hsum : HasDerivAt (fun z => ∑ j, normalizedKeyTransition β η r w z i j * state j)
      (∑ j, (-(β * η ^ 2) *
        (coordinateVector r i * w j + w i * coordinateVector r j)) * state j) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    exact (normalizedKeyTransition_hasDerivAt_zero β η r w i j).mul_const (state j)
  have hcoordinate : (∑ j, coordinateVector r j * state j) = state r := by
    rw [Finset.sum_eq_single r]
    · simp [coordinateVector]
    · intro j _ hj
      simp [coordinateVector, hj]
    · simp
  convert hsum using 1
  symm
  have hterm (j : ι) : (-(β * η ^ 2) *
        (coordinateVector r i * w j + w i * coordinateVector r j)) * state j =
      -(β * η ^ 2) *
        (coordinateVector r i * (w j * state j) + w i * (coordinateVector r j * state j)) := by
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcoordinate]
  by_cases hi : i = r <;> simp [coordinateVector, hi]

end MatrixComplexity.DeltaRule
