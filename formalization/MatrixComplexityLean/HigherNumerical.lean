import MatrixComplexityLean.HigherCrossRate

/-! # Numerical evaluations conditional on the rectangular exponent formula -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open DeltaRule AsymptoticCosts Real
variable {a b c e r x y z : ℝ}

/-- Paper hypothesis 2.1, with division by zero equal to zero. -/
def Hypothesis21 : Prop :=
  ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x →
    rankOmega x y z = x+y+(max ((x+y)*z-x*y) 0)^2/(4*x*y*z)

theorem omega_mono {x' y' z' : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z')
    (hx' : 0 ≤ x') (hy' : 0 ≤ y') (hz' : 0 ≤ z') :
    rankOmega x y z ≤ rankOmega x' y' z' := by
  apply omega_le_of_upper
  apply (weighted_upper hx' hy' hz').reduce
  filter_upwards [eventually_cast_one_lt] with n hn
  have hs {u v : ℝ} (h : u ≤ v) : side u n ≤ side v n :=
    Nat.ceil_mono (rpow_le_rpow_of_exponent_le hn.le h)
  exact Nat.cast_le.mpr (rectRank_mono (hs hx) (hs hy) (hs hz))

theorem square_value (H : Hypothesis21) : square = 9/4 := by
  unfold square
  rw [H _ _ _ zero_le_one le_rfl le_rfl]
  norm_num

theorem strassen_small (H : Hypothesis21) (ha : a ≤ 1) :
    strassenExponent a = 9/4 := by
  have h : rankOmega 1 a 1 ≤ square := omega_mono le_rfl ha le_rfl
    zero_le_one zero_le_one zero_le_one
  rw [strassenExponent,max_eq_left h,square_value H]

theorem strassen_large (H : Hypothesis21) (ha : 1 ≤ a) :
    strassenExponent a = a+1+1/(4*a) := by
  have h : square ≤ rankOmega 1 a 1 := omega_mono le_rfl ha le_rfl
    zero_le_one (zero_le_one.trans ha) zero_le_one
  rw [strassenExponent,max_eq_right h,rankOmega_rotate,H _ _ _ zero_le_one le_rfl ha]
  rw [show (a+1)*1-a*1=1 by ring,max_eq_left zero_le_one]
  ring

def gamma (a : ℝ) := rankOmega 1 a 2

theorem gamma_value (H : Hypothesis21) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    gamma a = 3+(max (3*a-2) 0)^2/(8*a) := by
  rw [gamma,rankOmega_rotate,rankOmega_rotate a,H _ _ _ ha ha' (by norm_num)]
  norm_num

theorem gamma_one (H : Hypothesis21) : gamma 1 = 25/8 := by
  rw [gamma_value H zero_le_one le_rfl]
  norm_num

def radius (a e : ℝ) := √((a/2)^2+e^2)
def width (a e : ℝ) := a/2 + radius a e
def area (e : ℝ) := (1+e)*(2-e)
def aspect (a e : ℝ) := width a e / area e
def excess (x : ℝ) := 3 + (max (3*x-1) 0)^2/(4*x)
def beta (a e : ℝ) := 3+(max (3*width a e-area e) 0)^2/(4*width a e*area e)

theorem area_pos (he : 0 ≤ e) (he' : e ≤ 1) : 0 < area e :=
  mul_pos (by linarith) (by linarith)
theorem radius_sq (a e : ℝ) : radius a e ^ 2 = (a/2)^2+e^2 := sq_sqrt (by positivity)
theorem radius_ge (a e : ℝ) : a/2 ≤ radius a e :=
  le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
theorem radius_le (ha : 0 ≤ a) (he : 0 ≤ e) : radius a e ≤ a/2+e :=
  sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
theorem width_pos (ha : 0 < a) (e : ℝ) : 0 < width a e := by
  unfold width; linarith [radius_ge a e]
theorem width_sq (a e : ℝ) : width a e ^ 2 = a*width a e + e^2 := by
  unfold width; nlinarith [radius_sq a e]
theorem aspect_pos (ha : 0 < a) (he : 0 ≤ e) (he' : e ≤ 1) : 0 < aspect a e :=
  div_pos (width_pos ha e) (area_pos he he')

theorem excess_min (hx : 0 < x) : 3 ≤ excess x :=
  le_add_of_nonneg_right (by positivity)

theorem excess_flat (hx : 3*x ≤ 1) : excess x = 3 := by
  simp [excess,max_eq_right (sub_nonpos.mpr hx)]

theorem excess_strict (hx : 0 < x) (hy : 1 < 3*y) (h : x < y) :
    excess x < excess y := by
  have hp := hx.trans h
  by_cases hl : 3*x ≤ 1
  · rw [excess_flat hl,excess,max_eq_left (sub_nonneg.mpr hy.le)]
    exact lt_add_of_pos_right _ (by have : 0 < 3*y-1 := sub_pos.mpr hy; positivity)
  rw [excess,excess,max_eq_left (by linarith : 0 ≤ 3*x-1),
    max_eq_left (by linarith : 0 ≤ 3*y-1),add_lt_add_iff_left,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have hn : 0 < 9*x*y-1 := by nlinarith
  nlinarith only [mul_pos (sub_pos.mpr h) hn]

theorem excess_mono (hx : 0 < x) (h : x ≤ y) : excess x ≤ excess y := by
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  rcases le_or_gt (3*y) 1 with h'|h'
  · rw [excess_flat h',excess_flat (by linarith : 3*x ≤ 1)]
  · exact (excess_strict hx h' h).le

theorem beta_aspect (he : 0 ≤ e) (he' : e ≤ 1) : beta a e = excess (aspect a e) := by
  have hp := area_pos he he'
  unfold beta excess aspect
  rw [show 3*(width a e/area e)-1=(3*width a e-area e)/area e by field_simp,
    show max ((3*width a e-area e)/area e) 0 = max (3*width a e-area e) 0/area e by
      simpa only [zero_div] using max_div_div_right hp.le (3*width a e-area e) 0]
  field_simp
  <;> ring

end MatrixComplexity.TensorAttention
