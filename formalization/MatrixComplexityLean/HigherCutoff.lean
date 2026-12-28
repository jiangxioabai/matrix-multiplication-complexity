import MatrixComplexityLean.HigherRoot

/-! # Exact cubic threshold and rational enclosure -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open DeltaRule AsymptoticCosts Real
variable {a b c e r x y z : ℝ}

def threshold (e : ℝ) := area e / 3 - 3*e^2 / area e

theorem threshold_max :
    ∃ e ∈ Icc (0:ℝ) (1/2), IsMaxOn threshold (Icc 0 (1/2)) e := by
  apply isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num))
  have hc : Continuous area := by unfold area; fun_prop
  exact (hc.continuousOn.div_const _).sub ((show Continuous (fun e : ℝ => 3*e^2)
    by fun_prop).continuousOn.div hc.continuousOn (fun x hx =>
      (area_pos hx.1 (by linarith [hx.2])).ne'))

def ac := threshold threshold_max.choose

theorem ac_spec : IsGreatest (threshold '' Icc (0:ℝ) (1/2)) ac := by
  obtain ⟨h₁,h₂⟩ := threshold_max.choose_spec
  refine ⟨⟨_,h₁,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact h₂ hx

theorem flat_test (he : 0 ≤ e) (he' : e ≤ 1) :
    3 * aspect a e ≤ 1 ↔ a ≤ threshold e := by
  have hp := area_pos he he'
  have hw : 0 < area e + 3*(width a e - a) := by
    unfold width
    linarith [radius_ge a e]
  rw [aspect,← mul_div_assoc,div_le_iff₀ hp,one_mul,threshold,le_sub_iff_add_le,
    ← le_sub_iff_add_le',div_le_iff₀ hp]
  constructor
  · intro hl
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) hw.le,width_sq a e]
  · intro hl
    by_contra! hh
    nlinarith only [hl,mul_pos (sub_pos.mpr hh) hw,width_sq a e]

theorem Split.cubic_iff (h : Split a e) (ha : 0 < a) :
    beta a e = 3 ↔ a ≤ ac := by
  have he : e ≤ 1 := by linarith [h.2.1]
  rw [beta_aspect h.1.le he]
  constructor
  · intro hh
    have hw : 3*aspect a e ≤ 1 := by
      by_contra! hw
      have hc := excess_strict (by norm_num : (0:ℝ)<1/3) hw (by linarith : 1/3 < aspect a e)
      rw [excess_flat (by norm_num : (3:ℝ)*(1/3) ≤ 1),hh] at hc
      exact lt_irrefl _ hc
    exact ((flat_test h.1.le he).mp hw).trans (ac_spec.2 ⟨e,⟨h.1.le,h.2.1.le⟩,rfl⟩)
  · intro hl
    obtain ⟨t,ht,hh⟩ := ac_spec.1
    have ht' : t ≤ 1 := by linarith [ht.2]
    rw [← hh] at hl
    exact excess_flat ((mul_le_mul_of_nonneg_left (h.minimum ha ht.1 ht') (by norm_num : (0:ℝ) ≤ 3)).trans
      ((flat_test ht.1 ht').mpr hl))

theorem threshold_majorant (he : 0 ≤ e) (he' : e ≤ 1) (x : ℝ) :
    threshold e ≤ (2*(1+x^2) + (1+x^2-6*x)^2/(4*(1+x^2)))/3 := by
  have hp := area_pos he he'
  have hc : 0 < 1+x^2 := by positivity
  have h₁ : threshold e ≤ ((1+x^2)*area e - 6*x*e)/3 := by
    unfold threshold
    field_simp
    nlinarith only [sq_nonneg (3*e-x*area e)]
  apply h₁.trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  unfold area
  nlinarith only [sq_nonneg (2*(1+x^2)*e-(1+x^2-6*x))]

theorem cubic_enclosure :
    6823459348993457/10000000000000000 < ac ∧ ac < 6823459348993460/10000000000000000 := by
  constructor
  · let t : ℝ := 9553384727555894/100000000000000000
    apply lt_of_lt_of_le _ (ac_spec.2 ⟨t,by norm_num [t],rfl⟩)
    norm_num [threshold,area,t]
  · obtain ⟨e,h,hh⟩ := ac_spec.1
    rw [← hh]
    apply (threshold_majorant h.1 (by linarith [h.2]) (137366067/1000000000)).trans_lt
    norm_num

end MatrixComplexity.TensorAttention
