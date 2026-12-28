import MatrixComplexityLean.AttentionPrecisionTaylor
import MatrixComplexityLean.PolynomialAttentionInputs
import MatrixComplexityLean.TranscendentalWork
import MatrixComplexityLean.NaturalWorkGrowth

/-! # The exact scalar readout and score stability -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}


variable [Fintype I] [Nonempty I]

def prob (w : Data I) (i : I) := Real.exp (w i) / ∑ j, Real.exp (w j)
def mean (w v : Data I) := (∑ j, Real.exp (w j) * v j) / ∑ j, Real.exp (w j)

theorem mean_sum (w v : Data I) : mean w v = ∑ i, prob w i * v i := by
  simp_rw [prob,div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  rfl

theorem mean_line (w v u : Data I) (t : ℝ) :
    mean (fun i => w i + t * u i) v = lineExpectation w u t v :=
  (lineExpectation_eq_ratio w u v t).symm

theorem mean_zero (w v u : Data I) : mean w v = lineExpectation w u 0 v := by
  simpa using mean_line w v u 0

theorem mean_abs (w v : Data I) (hv : ∀ j, |v j| ≤ 1) : |mean w v| ≤ 1 := by
  rw [mean_zero w v 0]
  exact lineExpectation_abs_le _ _ _ _ _ hv

theorem first_abs (w v u : Data I) (t : ℝ) (hη : 0 ≤ η)
    (hv : ∀ j, |v j| ≤ 1) (hu : ∀ j, |u j| ≤ η) :
    |firstMoment w u v t| ≤ η := by
  let E := lineExpectation w u t
  have h (j : I) : |(v j-E v) * u j| ≤ (1-E v * v j) * η := by
    rw [abs_mul]
    have hs := abs_le.mp (hv j)
    have ht := abs_le.mp (lineExpectation_abs_le w u t v 1 hv)
    change -1 ≤ E v ∧ E v ≤ 1 at ht
    have hl : |v j-E v| ≤ 1-E v*v j := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    exact mul_le_mul hl (hu _) (abs_nonneg _) ((abs_nonneg _).trans hl)
  have hc : firstMoment w u v t = ∑ j, lineProbability w u t j * ((v j - E v)*u j) := by
    change E (fun j => v j * u j) - E v * (∑ j, lineProbability w u t j * u j) = _
    rw [Finset.mul_sum]
    change (∑ j, lineProbability w u t j * (v j * u j)) - _ = _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hc]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j, lineProbability w u t j * ((1-E v*v j)*η) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_of_nonneg (lineProbability_nonneg w u t j)]
      exact mul_le_mul_of_nonneg_left (h j) (lineProbability_nonneg w u t j)
    _ = (1-E v*E v)*η := by
      conv_rhs =>
        arg 1
        rw [← lineProbability_sum w u t]
        rhs; rhs; change ∑ j, lineProbability w u t j * v j
      rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ η := by nlinarith [mul_nonneg (sq_nonneg (E v)) hη]

theorem stable (w z v : Data I) (hη : 0 ≤ η) (hv : ∀ j, |v j| ≤ 1)
    (he : ∀ j, |z j - w j| ≤ η) : |mean z v - mean w v| ≤ η := by
  let u := fun j => z j - w j
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (a:=(0:ℝ)) (b:=1) (f:=fun t => lineExpectation w u t v) (f':=firstMoment w u v)
    (C:=η) (fun t _ => (lineExpectation_hasDerivAt w u v t).hasDerivWithinAt)
    (fun t _ => by simpa [Real.norm_eq_abs] using first_abs w v u t hη hv he)
    1 (right_mem_Icc.mpr zero_le_one)
  simpa [Real.norm_eq_abs,← mean_line,u] using h

def value (x : Data (Inputs n d)) (j : Fin n) := x (vPort j)
def att (x : Data (Inputs n d)) (i : Fin n) := mean (score x i) (value x)
def cube (X : Type) := {x : Data X | ∀ i, |x i| ≤ 1}
def Approximates (D : Set (Data (Inputs n d))) (ε : ℝ) (s : ℕ) :=
  ∃ f, EAC D f s ∧ ∀ x ∈ D, ∀ i, |f x i - att x i| ≤ ε

def cost (D : Set (Data (Inputs n d))) (ε : ℝ) := sInf {s | Approximates D ε s}
def border (D : Set (Data (Inputs n d))) := sInf {s | ∀ ε : ℝ, 0 < ε → Approximates D ε s}

end MatrixComplexity.AttentionPrecision
