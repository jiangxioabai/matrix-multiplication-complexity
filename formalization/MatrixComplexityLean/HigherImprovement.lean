import MatrixComplexityLean.HigherDominant

/-! # Strict improvement and a rational certificate at linear width -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open DeltaRule AsymptoticCosts Real
variable {a b c e r x y z : ℝ}

theorem aspect_trial (ha : 2/3 < a) (hu : a ≤ 1) : aspect a (a/6) < a/2 := by
  have hp : 0 < a := by linarith
  have hr : radius a (a/6) ≤ 53*a/100 := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [sq_nonneg a]⟩
  have hs : 170/81 ≤ area (a/6) := by
    unfold area
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hu)]
  apply (div_lt_iff₀ (area_pos (by linarith : 0 ≤ a/6) (by linarith))).mpr
  unfold width
  nlinarith [mul_le_mul_of_nonneg_left hs hp.le]

theorem gamma_excess (H : Hypothesis21) (ha : 0 ≤ a) (hu : a ≤ 1) :
    gamma a = excess (a/2) := by
  rw [gamma_value H ha hu,excess,show 3*(a/2)-1=(3*a-2)/2 by ring,
    show max ((3*a-2)/2) 0 = max (3*a-2) 0 / 2 by
      simpa only [zero_div] using max_div_div_right (by norm_num : (0:ℝ) ≤ 2) (3*a-2) 0]
  ring

theorem Split.improvement (h : Split a e) (H : Hypothesis21)
    (ha : 2/3 < a) (hu : a ≤ 1) : beta a e < gamma a := by
  have hp : 0 < a := by linarith
  have he : e ≤ 1 := by linarith [h.2.1]
  rw [beta_aspect h.1.le he,gamma_excess H hp.le hu]
  exact excess_strict (aspect_pos hp h.1.le he) (by linarith)
    ((h.minimum hp (by linarith : 0 ≤ a/6) (by linarith)).trans_lt (aspect_trial ha hu))

theorem linear_certificate (h : Split 1 e) : beta 1 e < 3101038611/1000000000 := by
  let t : ℝ := 84063/500000
  let q : ℝ := 4801761537/10000000000
  have ht : 0 ≤ t := by norm_num [t]
  have ht' : t ≤ 1 := by norm_num [t]
  have hc : aspect 1 t ≤ q := by
    apply (div_le_iff₀ (area_pos ht ht')).mpr
    unfold width
    rw [← le_sub_iff_add_le']
    apply sqrt_le_iff.mpr
    norm_num [q,area,t]
  have he : e ≤ 1 := by linarith [h.2.1]
  rw [beta_aspect h.1.le he]
  apply (excess_mono (aspect_pos zero_lt_one h.1.le he)
    ((h.minimum zero_lt_one ht ht').trans hc)).trans_lt
  norm_num [excess,q]

end MatrixComplexity.TensorAttention
