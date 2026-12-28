import MatrixComplexityLean.Papers
import MatrixComplexityLean.ArithmeticCircuitDepth
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Taylor estimate for one-channel softmax attention

Along a score line the first derivative is a covariance. The second
derivative is a centered weighted moment, bounded uniformly over the
base scores. The estimates below yield Equation (8) of the paper.
-/

namespace MatrixComplexity.AttentionPrecision

open Set
open scoped BigOperators

noncomputable section

section ScoreLine

variable {I : Type*} [Fintype I] [Nonempty I]

def lineWeight (scores direction : I → ℝ) (t : ℝ) (j : I) : ℝ :=
  Real.exp (scores j + t * direction j)

def lineDenominator (scores direction : I → ℝ) (t : ℝ) : ℝ :=
  ∑ j, lineWeight scores direction t j

theorem lineDenominator_pos (scores direction : I → ℝ) (t : ℝ) :
    0 < lineDenominator scores direction t := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  have hw (j : I) : 0 < lineWeight scores direction t j := Real.exp_pos _
  exact (hw i).trans_le (Finset.single_le_sum (fun j _ => (hw j).le) (Finset.mem_univ i))

def lineProbability (scores direction : I → ℝ) (t : ℝ) (j : I) : ℝ :=
  lineWeight scores direction t j / lineDenominator scores direction t

theorem lineProbability_nonneg (scores direction : I → ℝ) (t : ℝ) (j : I) :
    0 ≤ lineProbability scores direction t j :=
  div_nonneg (Real.exp_pos _).le (lineDenominator_pos scores direction t).le

theorem lineProbability_sum (scores direction : I → ℝ) (t : ℝ) :
    ∑ j, lineProbability scores direction t j = 1 := by
  unfold lineProbability
  rw [← Finset.sum_div]
  exact div_self (lineDenominator_pos scores direction t).ne'

/-- Expectation is linear in its observable at each fixed score vector. -/
def lineExpectation (scores direction : I → ℝ) (t : ℝ) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ j, lineProbability scores direction t j * f j
  map_add' f g := by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem lineExpectation_constant (scores direction : I → ℝ) (t c : ℝ) :
    lineExpectation scores direction t (fun _ => c) = c := by
  change (∑ j, lineProbability scores direction t j * c) = c
  rw [← Finset.sum_mul, lineProbability_sum, one_mul]

theorem lineExpectation_abs_le (scores direction : I → ℝ) (t : ℝ) (v : I → ℝ)
    (H : ℝ) (hv : ∀ j, |v j| ≤ H) : |lineExpectation scores direction t v| ≤ H := by
  change |∑ j, lineProbability scores direction t j * v j| ≤ H
  calc
    _ ≤ ∑ j, |lineProbability scores direction t j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, lineProbability scores direction t j * |v j| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_mul, abs_of_nonneg (lineProbability_nonneg scores direction t j)]
    _ ≤ ∑ j, lineProbability scores direction t j * H := by
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hv j)
        (lineProbability_nonneg scores direction t j))
    _ = _ := by rw [← Finset.sum_mul, lineProbability_sum, one_mul]

private def lineMoment (scores direction v : I → ℝ) (t : ℝ) : ℝ :=
  ∑ j, lineWeight scores direction t j * v j

theorem lineExpectation_eq_ratio (scores direction v : I → ℝ) (t : ℝ) :
    lineExpectation scores direction t v =
      (∑ j, lineWeight scores direction t j * v j) / lineDenominator scores direction t := by
  change (∑ j, lineWeight scores direction t j / lineDenominator scores direction t * v j) = _
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]

private theorem lineWeight_hasDerivAt (scores direction : I → ℝ) (t : ℝ) (j : I) :
    HasDerivAt (fun x => lineWeight scores direction x j)
      (lineWeight scores direction t j * direction j) t := by
  have h := (((hasDerivAt_id t).mul_const (direction j)).const_add (scores j)).exp
  simpa [lineWeight] using h

private theorem lineMoment_hasDerivAt (scores direction v : I → ℝ) (t : ℝ) :
    HasDerivAt (lineMoment scores direction v)
      (lineMoment scores direction (fun j => v j * direction j) t) t := by
  unfold lineMoment
  apply HasDerivAt.fun_sum
  intro j _
  convert (lineWeight_hasDerivAt scores direction t j).mul_const (v j) using 1 <;> ring

private theorem lineDenominator_hasDerivAt (scores direction : I → ℝ) (t : ℝ) :
    HasDerivAt (lineDenominator scores direction) (lineMoment scores direction direction t) t := by
  convert lineMoment_hasDerivAt scores direction (fun _ => 1) t using 1
  · funext x
    simp [lineMoment, lineDenominator]
  · simp [lineMoment]

def firstMoment (scores direction v : I → ℝ) (t : ℝ) : ℝ :=
  lineExpectation scores direction t (fun j => v j * direction j) -
    lineExpectation scores direction t v * lineExpectation scores direction t direction

def secondMoment (scores direction v : I → ℝ) (t : ℝ) : ℝ :=
  lineExpectation scores direction t (fun j => (v j - lineExpectation scores direction t v) *
    (direction j - lineExpectation scores direction t direction) ^ 2)

theorem lineExpectation_hasDerivAt (scores direction v : I → ℝ) (t : ℝ) :
    HasDerivAt (fun x => lineExpectation scores direction x v) (firstMoment scores direction v t) t := by
  have hd := (lineDenominator_pos scores direction t).ne'
  have h := (lineMoment_hasDerivAt scores direction v t).div (lineDenominator_hasDerivAt scores direction t) hd
  have he :
      (lineMoment scores direction (fun j => v j * direction j) t * lineDenominator scores direction t -
        lineMoment scores direction v t * lineMoment scores direction direction t) /
        lineDenominator scores direction t ^ 2 = firstMoment scores direction v t := by
    unfold firstMoment
    simp_rw [lineExpectation_eq_ratio]
    change _ = lineMoment scores direction (fun j => v j * direction j) t / lineDenominator scores direction t -
      (lineMoment scores direction v t / lineDenominator scores direction t) *
        (lineMoment scores direction direction t / lineDenominator scores direction t)
    field_simp [hd] <;> ring
  rw [he] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (lineExpectation_eq_ratio scores direction v))

private theorem secondMoment_expansion (scores direction v : I → ℝ) (t : ℝ) :
    let E := lineExpectation scores direction t
    let a := E v
    let b := E direction
    secondMoment scores direction v t =
      E (fun j => v j * direction j ^ 2) -
        2 * b * E (fun j => v j * direction j) - a * E (fun j => direction j ^ 2) + 2 * a * b ^ 2 := by
  let E := lineExpectation scores direction t
  let a := E v
  let b := E direction
  have hf : (fun j => (v j - a) * (direction j - b) ^ 2) =
      (fun j => v j * direction j ^ 2) - (2 * b) • (fun j => v j * direction j) + b ^ 2 • v -
        a • (fun j => direction j ^ 2) + (2 * a * b) • direction - (fun _ => a * b ^ 2) := by
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change E (fun j => (v j - a) * (direction j - b) ^ 2) = _
  rw [hf]
  simp only [map_add, map_sub, LinearMap.map_smul, smul_eq_mul]
  have hconst : E (fun _ => a * b ^ 2) = a * b ^ 2 := lineExpectation_constant scores direction t _
  rw [hconst]
  change E (fun j => v j * direction j ^ 2) - _ + b ^ 2 * a - _ + _ * b - _ = _
  ring

theorem firstMoment_hasDerivAt (scores direction v : I → ℝ) (t : ℝ) :
    HasDerivAt (firstMoment scores direction v) (secondMoment scores direction v t) t := by
  let E := lineExpectation scores direction t
  have h := (lineExpectation_hasDerivAt scores direction (fun j => v j * direction j) t).sub
    ((lineExpectation_hasDerivAt scores direction v t).mul
      (lineExpectation_hasDerivAt scores direction direction t))
  change HasDerivAt (firstMoment scores direction v)
    (firstMoment scores direction (fun j => v j * direction j) t -
      (firstMoment scores direction v t * E direction + E v * firstMoment scores direction direction t)) t at h
  apply h.congr_deriv
  rw [secondMoment_expansion]
  have h₁ : (fun j => v j * direction j * direction j) = fun j => v j * direction j ^ 2 := by
    funext j
    ring
  have h₂ : (fun j => direction j * direction j) = fun j => direction j ^ 2 := by
    funext j
    ring
  simp only [firstMoment, h₁, h₂, E]
  ring

/-- Uniform curvature on the entire real score line. No bound on the
base scores is needed. -/
theorem secondMoment_abs_le (scores direction v : I → ℝ) (t H : ℝ) (hH : 0 ≤ H)
    (hu : ∀ j, |direction j| ≤ H) (hv : ∀ j, |v j| ≤ 1) :
    |secondMoment scores direction v t| ≤ 8 * H ^ 2 := by
  let E := lineExpectation scores direction t
  have ha : |E v| ≤ 1 := lineExpectation_abs_le scores direction t v 1 hv
  have hb : |E direction| ≤ H := lineExpectation_abs_le scores direction t direction H hu
  apply lineExpectation_abs_le
  intro j
  have hcv : |v j - E v| ≤ 2 := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hv j])
  have hcu : |direction j - E direction| ≤ 2 * H := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hu j])
  rw [abs_mul, abs_pow]
  calc
    _ ≤ 2 * (2 * H) ^ 2 := mul_le_mul hcv (pow_le_pow_left₀ (abs_nonneg _) hcu _) (by positivity) (by norm_num)
    _ = _ := by ring

end ScoreLine

section Remainder

/-- The quadratic barrier proves the factor one half using pointwise
second-derivative bounds. The interval starts at zero. -/
theorem boundedSecondDerivative_remainder (f f₁ f₂ : ℝ → ℝ)
    (h₁ : ∀ x, HasDerivAt f (f₁ x) x) (h₂ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (C t : ℝ) (ht : 0 ≤ t) (hC : ∀ x, |f₂ x| ≤ C) :
    |f t - f 0 - t * f₁ 0| ≤ C * t ^ 2 / 2 := by
  have hfirst (x : ℝ) (hx : x ∈ Set.Icc 0 t) : |f₁ x - f₁ 0| ≤ C * x := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := (0 : ℝ)) (b := t) (f := f₁) (f' := f₂) (C := C)
      (fun y _ => (h₂ y).hasDerivWithinAt) (fun y _ => by simpa [Real.norm_eq_abs] using hC y) x hx
    simpa only [Real.norm_eq_abs, sub_zero] using h
  let err := fun x => f x - f 0 - x * f₁ 0
  have he (x : ℝ) : HasDerivAt err (f₁ x - f₁ 0) x := by
    simpa only [err, one_mul,id_eq] using! ((h₁ x).sub_const (f 0)).sub ((hasDerivAt_id x).mul_const (f₁ 0))
  let barrier := fun s x => C / 2 * x ^ 2 + s * err x
  have hd (s x : ℝ) : HasDerivAt (barrier s) (C * x + s * (f₁ x - f₁ 0)) x := by
    have hq := ((hasDerivAt_id x).pow 2).const_mul (C / 2)
    convert hq.add ((he x).const_mul s) using 1
    · funext u
      simp [barrier]
    · simp [id_eq] <;> ring
  have hnonneg (s : ℝ) (hs : |s| ≤ 1) : 0 ≤ barrier s t := by
    have hmono : MonotoneOn (barrier s) (Set.Icc 0 t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun x _ => (hd s x).continuousAt.continuousWithinAt)
        (fun x _ => (hd s x).hasDerivWithinAt)
        (fun x hx => by
          have habs : |s * (f₁ x - f₁ 0)| ≤ C * x := by
            rw [abs_mul]
            calc
              _ ≤ 1 * |f₁ x - f₁ 0| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
              _ = |f₁ x - f₁ 0| := one_mul _
              _ ≤ _ := hfirst x (interior_subset hx)
          linarith [(abs_le.mp habs).1])
    have hb0 : barrier s 0 = 0 := by simp [barrier, err]
    have hh := hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    simpa only [hb0] using hh
  have hp := hnonneg 1 (by norm_num)
  have hn := hnonneg (-1) (by norm_num)
  change 0 ≤ C / 2 * t ^ 2 + 1 * err t at hp
  change 0 ≤ C / 2 * t ^ 2 + (-1) * err t at hn
  change |err t| ≤ C * t ^ 2 / 2
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

variable {I : Type*} [Fintype I] [Nonempty I]

theorem lineExpectation_taylor_bound (scores direction values : I → ℝ)
    (H t : ℝ) (hH : 0 ≤ H) (ht : 0 ≤ t)
    (hu : ∀ j, |direction j| ≤ H) (hv : ∀ j, |values j| ≤ 1) :
    |lineExpectation scores direction t values - lineExpectation scores direction 0 values -
      t * firstMoment scores direction values 0| ≤ 4 * H ^ 2 * t ^ 2 := by
  have h := boundedSecondDerivative_remainder
    (fun x => lineExpectation scores direction x values) (firstMoment scores direction values)
    (secondMoment scores direction values) (lineExpectation_hasDerivAt scores direction values)
    (firstMoment_hasDerivAt scores direction values) (8 * H ^ 2) t ht
    (fun x => secondMoment_abs_le scores direction values x H hH hu hv)
  convert h using 1 <;> ring

/-- Dot products of cube-bounded tail coordinates obey the uniform
direction bound used by the paper. -/
theorem cubeDot_abs_le {h : ℕ} (X Y : Fin h → ℝ) (hx : ∀ j, |X j| ≤ 1) (hy : ∀ j, |Y j| ≤ 1) :
    |∑ j, X j * Y j| ≤ (h : ℝ) := by
  calc
    _ ≤ ∑ j, |X j * Y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin h, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul (hx j) (hy j) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = _ := by simp

end Remainder

section Batch

variable {R I : Type*} [Fintype R] [Fintype I] [Nonempty I]

/-- After summing the rows and dividing by the score increment, the
uniform approximation error and Taylor error add. -/
theorem summed_scaledTaylor_bound (scores direction : R → I → ℝ) (values : I → ℝ) (approx : R → ℝ)
    (H ε t : ℝ) (hH : 0 ≤ H) (ht : 0 < t)
    (hu : ∀ i j, |direction i j| ≤ H) (hv : ∀ j, |values j| ≤ 1)
    (happrox : ∀ i, |approx i - lineExpectation (scores i) (direction i) t values| ≤ ε) :
    |((∑ i, approx i) - ∑ i, lineExpectation (scores i) (direction i) 0 values) / t -
      ∑ i, firstMoment (scores i) (direction i) values 0| ≤
      (Fintype.card R : ℝ) * (ε / t + 4 * H ^ 2 * t) := by
  let f (i : R) (x : ℝ) := lineExpectation (scores i) (direction i) x values
  let slope (i : R) := firstMoment (scores i) (direction i) values 0
  have hper (i : R) : |(approx i - f i 0) / t - slope i| ≤ ε / t + 4 * H ^ 2 * t := by
    have hT : |f i t - f i 0 - t * slope i| ≤ 4 * H ^ 2 * t ^ 2 :=
      lineExpectation_taylor_bound (scores i) (direction i) values H t hH ht.le (hu i) hv
    have he : (approx i - f i 0) / t - slope i =
        ((approx i - f i t) + (f i t - f i 0 - t * slope i)) / t := by
      field_simp [ht.ne'] <;> ring
    rw [he, abs_div, abs_of_pos ht]
    calc
      _ ≤ (|approx i - f i t| + |f i t - f i 0 - t * slope i|) / t :=
        div_le_div_of_nonneg_right (abs_add_le _ _) ht.le
      _ ≤ (ε + 4 * H ^ 2 * t ^ 2) / t :=
        div_le_div_of_nonneg_right (add_le_add (happrox i) hT) ht.le
      _ = _ := by field_simp [ht.ne'] <;> ring
  have hSum : ((∑ i, approx i) - ∑ i, f i 0) / t - ∑ i, slope i =
      ∑ i, ((approx i - f i 0) / t - slope i) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_sub_distrib]
  change |((∑ i, approx i) - ∑ i, f i 0) / t - ∑ i, slope i| ≤ _
  rw [hSum]
  calc
    _ ≤ ∑ i, |(approx i - f i 0) / t - slope i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : R, (ε / t + 4 * H ^ 2 * t) := Finset.sum_le_sum (fun i _ => hper i)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul] <;> ring

/-- Equation (8) at the paper's choice t=√ε/H. The result is
pointwise in the rows and directions, hence uniform over the cube. -/
theorem precision_scaledTaylor_bound (scores direction : R → I → ℝ) (values : I → ℝ) (approx : R → ℝ)
    (H ε : ℝ) (hH : 0 < H) (hε : 0 < ε)
    (hu : ∀ i j, |direction i j| ≤ H) (hv : ∀ j, |values j| ≤ 1)
    (happrox : ∀ i, |approx i - lineExpectation (scores i) (direction i) (Real.sqrt ε / H) values| ≤ ε) :
    |((∑ i, approx i) - ∑ i, lineExpectation (scores i) (direction i) 0 values) / (Real.sqrt ε / H) -
      ∑ i, firstMoment (scores i) (direction i) values 0| ≤
      5 * (Fintype.card R : ℝ) * H * Real.sqrt ε := by
  let t := Real.sqrt ε / H
  have hr : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have ht : 0 < t := div_pos hr hH
  have hb := summed_scaledTaylor_bound scores direction values approx H ε t hH.le ht hu hv happrox
  have hs : ε / t = H * Real.sqrt ε := by
    change ε / (Real.sqrt ε / H) = _
    rw [div_div_eq_mul_div]
    apply (div_eq_iff hr.ne').mpr
    calc
      ε * H = (Real.sqrt ε) ^ 2 * H := congrArg (fun x => x * H) (Real.sq_sqrt hε.le).symm
      _ = _ := by ring
  have ht' : 4 * H ^ 2 * t = 4 * H * Real.sqrt ε := by
    dsimp only [t]
    field_simp [hH.ne'] <;> ring
  have heq : (Fintype.card R : ℝ) * (ε / t + 4 * H ^ 2 * t) =
      5 * (Fintype.card R : ℝ) * H * Real.sqrt ε := by
    rw [hs, ht']
    ring
  exact hb.trans_eq heq

end Batch

section Marker

def anchorValues (m : ℕ) : Fin (m + 1) → ℝ := Fin.cons (1 / 2) 0
def anchorScore {m : ℕ} (tail : Fin m → ℝ) : Fin (m + 1) → ℝ := Fin.cons 0 tail

def markerCoefficient {m : ℕ} (s : Fin m → ℝ) (j : Fin m) : ℝ :=
  -Real.exp (s j) / (2 * (1 + ∑ k, Real.exp (s k)) ^ 2)

/-- For the anchor with zero score and slope and value one half, the
first Taylor coefficient is exactly the fixed marker matrix applied
to the tail score direction. -/
theorem anchor_firstMoment {m : ℕ} (s u : Fin m → ℝ) :
    firstMoment (anchorScore s) (anchorScore u) (anchorValues m) 0 =
      ∑ j, markerCoefficient s j * u j := by
  let D : ℝ := 1 + ∑ j, Real.exp (s j)
  have hd : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => (Real.exp_pos (s j)).le)
  have hD : lineDenominator (anchorScore s) (anchorScore u) 0 = D := by
    simp [D, lineDenominator, Fin.sum_univ_succ, lineWeight, anchorScore]
  have hv : lineExpectation (anchorScore s) (anchorScore u) 0 (anchorValues m) = (1 / 2) / D := by
    rw [lineExpectation_eq_ratio, hD, Fin.sum_univ_succ]
    simp [lineWeight, anchorScore, anchorValues]
  have hu : lineExpectation (anchorScore s) (anchorScore u) 0 (anchorScore u) =
      (∑ j, Real.exp (s j) * u j) / D := by
    rw [lineExpectation_eq_ratio, hD, Fin.sum_univ_succ]
    simp [lineWeight, anchorScore]
  have hcross : lineExpectation (anchorScore s) (anchorScore u) 0
      (fun j => anchorValues m j * anchorScore u j) = 0 := by
    rw [lineExpectation_eq_ratio, hD, Fin.sum_univ_succ]
    simp [lineWeight, anchorScore, anchorValues]
  rw [firstMoment, hcross, hv, hu]
  calc
    _ = (-(1 / 2 : ℝ) / D ^ 2) * ∑ j, Real.exp (s j) * u j := by
      field_simp [hd.ne'] <;> ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change -(1 / 2 : ℝ) / D ^ 2 * (Real.exp (s j) * u j) =
        (-Real.exp (s j) / (2 * D ^ 2)) * u j
      field_simp [hd.ne'] <;> ring

def markerTailDirection {m h : ℕ} (X : Fin h → ℝ) (Y : Fin m → Fin h → ℝ) : Fin m → ℝ :=
  fun j => ∑ k, X k * Y j k

/-- The paper's scalar bound specialized to marker scores and to the
entire tail cube. The first-order term is the stated weighted
bilinear pairing, with the marker coefficients held fixed. -/
theorem markedCube_scaledTaylor_bound {R : Type*} [Fintype R] {m h : ℕ} (hh : 0 < h)
    (scores : R → Fin m → ℝ) (X : R → Fin h → ℝ) (Y : Fin m → Fin h → ℝ) (approx : R → ℝ)
    (ε : ℝ) (hε : 0 < ε)
    (hX : ∀ i k, |X i k| ≤ 1) (hY : ∀ j k, |Y j k| ≤ 1)
    (happrox : ∀ i, |approx i -
      lineExpectation (anchorScore (scores i)) (anchorScore (markerTailDirection (X i) Y))
        (Real.sqrt ε / h) (anchorValues m)| ≤ ε) :
    |((∑ i, approx i) - ∑ i, lineExpectation (anchorScore (scores i))
        (anchorScore (markerTailDirection (X i) Y)) 0 (anchorValues m)) / (Real.sqrt ε / h) -
       ∑ i, ∑ j, markerCoefficient (scores i) j * markerTailDirection (X i) Y j| ≤
      5 * (Fintype.card R : ℝ) * h * Real.sqrt ε := by
  have hH : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  have hu (i : R) (j : Fin (m + 1)) : |anchorScore (markerTailDirection (X i) Y) j| ≤ (h : ℝ) := by
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa [anchorScore] using hH.le
    · simpa [anchorScore, markerTailDirection] using cubeDot_abs_le (X i) (Y k) (hX i) (hY k)
  have hv (j : Fin (m + 1)) : |anchorValues m j| ≤ 1 := by
    refine Fin.cases ?_ (fun k => ?_) j <;> norm_num [anchorValues]
  have hbound := precision_scaledTaylor_bound (fun i => anchorScore (scores i))
    (fun i => anchorScore (markerTailDirection (X i) Y)) (anchorValues m) approx (h : ℝ) ε
    hH hε hu hv happrox
  simpa only [anchor_firstMoment] using hbound

end Marker

section Compiler

open MatrixComplexity.ArithmeticCircuitDepth
open MatrixComplexity.MatrixProductVerification.AnalyticRank
open MatrixComplexity.MatrixProductVerification.ReverseCompiler

private def rowSumTree {R : Type*} : (n : ℕ) → (Fin (n + 1) → R) → SumTree R
  | 0, read => .leaf (read 0)
  | n + 1, read => .branch (.leaf (read 0)) (rowSumTree n (fun i => read i.succ))

private theorem rowSumTree_eval {R : Type*} (n : ℕ) (read : Fin (n + 1) → R) (value : R → ℝ) :
    (rowSumTree n read).eval value = ∑ i, value (read i) := by
  induction n with
  | zero => simp [rowSumTree, SumTree.eval, Fin.sum_univ_succ]
  | succ n ih => simp [rowSumTree, SumTree.eval, Fin.sum_univ_succ, ih]

private theorem rowSumTree_additions {R : Type*} (n : ℕ) (read : Fin (n + 1) → R) :
    (rowSumTree n read).additions = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rowSumTree, SumTree.additions, ih]

private theorem sumTree_regularAt {X R I : Type*} (t : SumTree I) (c : Code X R) (read : I → R)
    (input : X → ℝ) :
    (t.compile c read).RegularAt input ↔ c.RegularAt input := by
  induction t generalizing R with
  | leaf i => simp [SumTree.compile]
  | branch left right hl hr => simp [SumTree.compile, hl, hr]

/-- The sum of n+1 output ports uses precisely n additional additions,
as needed for the scalar target in the high-precision proof. -/
def compileAttentionRowSum {X R : Type*} {n : ℕ} (c : Code X R) (row : Fin (n + 1) → R) :
    Code X (Option R) :=
  (rowSumTree n row).compile c id

theorem compileAttentionRowSum_spec {X R : Type*} {n : ℕ} (c : Code X R) (row : Fin (n + 1) → R)
    (input : X → ℝ) :
    (compileAttentionRowSum c row).value input none = ∑ i, c.value input (row i) ∧
      (compileAttentionRowSum c row).arithmeticCount = c.arithmeticCount + n ∧
      ((compileAttentionRowSum c row).RegularAt input ↔ c.RegularAt input) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [compileAttentionRowSum, rowSumTree_eval]
  · simp [compileAttentionRowSum, rowSumTree_additions]
  · exact sumTree_regularAt _ _ _ _

/-- Form the scaled finite-precision target from the already computed
row outputs. The baseline and positive scaling step are constants. -/
def compileScaledAttentionRows {X R : Type*} {n : ℕ} (c : Code X R) (row : Fin (n + 1) → R)
    (baseline step : ℝ) : Code X (Option R) :=
  let sum := compileAttentionRowSum c row
  let withBaseline := sum.constantWire baseline
  let difference := withBaseline.subWire (some none) none
  let withStep := difference.constantWire step
  (withStep.divWire (some none) none).view fun
    | none => none
    | some r => some (some (some (some (some r))))

theorem compileScaledAttentionRows_spec {X R : Type*} {n : ℕ} (c : Code X R) (row : Fin (n + 1) → R)
    (baseline step : ℝ) (hstep : step ≠ 0) (input : X → ℝ) :
    (compileScaledAttentionRows c row baseline step).value input none =
        ((∑ i, c.value input (row i)) - baseline) / step ∧
      (compileScaledAttentionRows c row baseline step).arithmeticCount = c.arithmeticCount + n + 2 ∧
      ((compileScaledAttentionRows c row baseline step).RegularAt input ↔ c.RegularAt input) := by
  have h := compileAttentionRowSum_spec c row input
  refine ⟨?_, ?_, ?_⟩
  · simp [compileScaledAttentionRows, h.1]
  · simp [compileScaledAttentionRows, Code.constantWire, Code.subWire, Code.divWire, Gate.arithmeticCost, h.2.1]
      <;> omega
  · simp [compileScaledAttentionRows, hstep, h.2.2]

end Compiler

end

end MatrixComplexity.AttentionPrecision
