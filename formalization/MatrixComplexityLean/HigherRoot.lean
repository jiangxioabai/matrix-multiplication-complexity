import MatrixComplexityLean.HigherNumerical

/-! # Existence, uniqueness and optimality of the split in equation (19) -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open DeltaRule AsymptoticCosts Real
variable {a b c e r x y z : ℝ}

def equation (a e : ℝ) := 4*e*(e^2+2)^2 - a^2*(4-7*e-2*e^2)
def Split (a e : ℝ) := 0 < e ∧ e < 1/2 ∧ equation a e = 0

def slope (a e : ℝ) := (a/2)*(1-2*e)*width a e - e*(e^2+2)

theorem slope_exists (ha : 0 < a) : ∃ e, 0 < e ∧ e < 1/2 ∧ slope a e = 0 := by
  have hc : Continuous (slope a) := by unfold slope width radius; fun_prop
  have h₀ : 0 < slope a 0 := by
    simp only [slope,mul_zero,sub_zero,mul_one,zero_mul]
    exact mul_pos (half_pos ha) (width_pos ha _)
  have h₁ : slope a (1/2) < 0 := by norm_num [slope]
  obtain ⟨e,he,hh⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/2) hc.continuousOn
    (show (0:ℝ) ∈ Icc (slope a (1/2)) (slope a 0) from ⟨h₁.le,h₀.le⟩)
  exact ⟨e,he.1.lt_of_ne (by rintro rfl; linarith),
    he.2.lt_of_ne (by rintro rfl; linarith),hh⟩

theorem slope_eq (he : 0 < e) (h : slope a e = 0) : equation a e = 0 := by
  let c := (a/2)*(1-2*e)
  have hh : c*width a e = e*(e^2+2) := sub_eq_zero.mp h
  apply (mul_eq_zero.mp (show e*equation a e = 0 from ?_)).resolve_left he.ne'
  calc
    _ = 4*((e*(e^2+2))^2 - a*c*(e*(e^2+2)) - c^2*e^2) := by unfold equation c; ring
    _ = 4*c^2*((width a e)^2-a*width a e-e^2) := by rw [← hh]; ring
    _ = 0 := by rw [width_sq]; ring

theorem equation_mono (a : ℝ) : StrictMonoOn (equation a) (Ici 0) := by
  intro x hx y hy h
  change 0 ≤ x at hx
  have hh := pow_le_pow_left₀ hx h.le 2
  have hu := mul_lt_mul_of_pos_left h (by norm_num : (0:ℝ)<4)
  have hv := mul_lt_mul_of_pos_right hu (show 0 < (x^2+2)^2 by positivity)
  have hw := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ x^2+2 by positivity) (add_le_add_left hh 2) 2)
    (show 0 ≤ 4*y by linarith)
  have he := mul_le_mul_of_nonneg_left (show 4-7*y-2*y^2 ≤ 4-7*x-2*x^2 by linarith) (sq_nonneg a)
  unfold equation
  linarith only [hv.trans_le hw,he]

theorem split_unique (ha : 0 < a) : ∃! e, Split a e := by
  obtain ⟨e,h₁,h₂,h₃⟩ := slope_exists ha
  have hh := slope_eq h₁ h₃
  exact ⟨e,⟨h₁,h₂,hh⟩,fun y hy =>
    (equation_mono a).injOn hy.1.le h₁.le (hy.2.2.trans hh.symm)⟩

theorem Split.stationary (h : Split a e) (ha : 0 < a) :
    (1-2*e)*radius a e*width a e = e*area e := by
  obtain ⟨x,h₁,h₂,h₃⟩ := slope_exists ha
  have hx : x=e := (split_unique ha).unique ⟨h₁,h₂,slope_eq h₁ h₃⟩ h
  subst x
  have hw : radius a e * width a e = e^2 + a/2*width a e := by
    unfold width
    nlinarith only [radius_sq a e]
  rw [mul_assoc,hw]
  unfold area
  unfold slope at h₃
  linarith

theorem Split.small (h : Split a e) (ha : 0 < a) (hu : a ≤ 1) : e < 17/100 := by
  have hp : 0 < equation a (17/100) := by
    unfold equation
    nlinarith [pow_le_pow_left₀ ha.le hu 2]
  by_contra! h'
  exact hp.not_ge ((equation_mono a).monotoneOn (by norm_num) h.1.le h' |>.trans h.2.2.le)

theorem tangent (a e x : ℝ) :
    e*(x-e) ≤ radius a e * (width a x - width a e) := by
  have h : (a/2)^2+e*x ≤ radius a e * radius a x := by
    apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    nlinarith only [mul_nonneg (sq_nonneg (a/2)) (sq_nonneg (x-e))]
  unfold width
  nlinarith only [h,radius_sq a e]

theorem Split.minimum (h : Split a e) (ha : 0 < a) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    aspect a e ≤ aspect a x := by
  have he : e ≤ 1 := by linarith [h.2.1]
  have hr := (half_pos ha).trans_le (radius_ge a e)
  apply (div_le_div_iff₀ (area_pos h.1.le he) (area_pos hx hx')).mpr
  apply le_of_mul_le_mul_left _ hr
  have ht := mul_le_mul_of_nonneg_left (tangent a e x) (area_pos h.1.le he).le
  have hw := mul_nonneg (mul_pos hr (width_pos ha e)).le (sq_nonneg (x-e))
  have hg := congrArg (fun t => t*(x-e)) (h.stationary ha)
  unfold area at *
  nlinarith only [ht,hw,hg]

end MatrixComplexity.TensorAttention
