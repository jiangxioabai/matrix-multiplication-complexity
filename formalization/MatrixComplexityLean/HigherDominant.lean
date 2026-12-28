import MatrixComplexityLean.HigherRoot

/-! # All terms in the optimized four-product bound -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open DeltaRule AsymptoticCosts Real
variable {a b c e r x y z : ℝ}

def dominant (a e : ℝ) := rankOmega (width a e) (e+1) (2-e)

theorem dominant_value (H : Hypothesis21) (ha : 0 < a) (hu : a ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1/2) : dominant a e = beta a e := by
  have hw : width a e ≤ e+1 := by unfold width; linarith [radius_le ha.le he]
  rw [dominant,rankOmega_symm,H _ _ _ (width_pos ha e).le hw (by linarith),
    show 2-e+(e+1)=3 by ring,show (2-e)*(e+1)=area e by unfold area; ring,
    show 4*(2-e)*(e+1)*width a e = 4*width a e*area e by unfold area; ring]
  rfl

theorem dominant_min (H : Hypothesis21) (ha : 0 < a) (hu : a ≤ 1)
    (h : Split a e) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    beta a e ≤ dominant a x := by
  have he : e ≤ 1 := by linarith [h.2.1]
  have aux {y} (hy : 0 ≤ y) (hy' : y ≤ 1/2) : beta a e ≤ dominant a y := by
    rw [dominant_value H ha hu hy hy',beta_aspect h.1.le he,beta_aspect hy (by linarith)]
    exact excess_mono (aspect_pos ha h.1.le he) (h.minimum ha hy (by linarith))
  rcases le_or_gt x (1/2) with hl|hl
  · exact aux hx hl
  have hw : width a (1-x) ≤ width a x := by
    unfold width radius
    exact add_le_add_right (sqrt_le_sqrt (by nlinarith)) _
  apply (aux (sub_nonneg.mpr hx') (by linarith)).trans
  rw [dominant,dominant,show 1-x+1=2-x by ring,show 2-(1-x)=x+1 by ring,
    rankOmega_symm,rankOmega_rotate,rankOmega_rotate (2-x)]
  exact omega_mono hw le_rfl le_rfl (width_pos ha _).le (by linarith) (by linarith)

theorem first_flat (H : Hypothesis21) (hb : 0 < b) (hb' : b ≤ 1/2)
    (he : 0 ≤ e) (he' : e ≤ 17/100) (hr : b ≤ r) :
    rankOmega (r+1) (e+b) (1-e+b) = 2+b+r-e := by
  have hh : (r+1+(1-e+b))*(e+b)-(r+1)*(1-e+b) ≤ 0 := by
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 2*e-1 ≤ 0 by linarith)
      (sub_nonneg.mpr hr),mul_le_mul_of_nonneg_left hb' he]
  rw [rankOmega_symm,rankOmega_rotate,rankOmega_rotate (e+b),
    H _ _ _ (by linarith) (by linarith) (by linarith),max_eq_right hh]
  ring

theorem bill_exact (H : Hypothesis21) (ha : 0 < a) (hu : a ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 17/100) : max 3 (B (a/2) e) = beta a e := by
  have ht : 2+a/2+radius a e-e ≤ 3 := by linarith [radius_le ha.le he]
  have hl : 1+2*(a/2)+radius a e+e ≤ 3 := by linarith [radius_le ha.le he]
  have hd : rankOmega (radius a e + a/2) (e+1) (2-e) = beta a e := by
    rw [add_comm (radius a e)]
    exact dominant_value H ha hu he (by linarith)
  have hm : 3 ≤ beta a e := le_add_of_nonneg_right
    (div_nonneg (sq_nonneg _) (mul_nonneg
      (mul_nonneg (by norm_num) (width_pos ha e).le) (area_pos he (by linarith)).le))
  change max 3 (bill (a/2) e (radius a e)) = beta a e
  rw [bill,hd,first_flat H (half_pos ha) (by linarith) he he' (radius_ge a e),
    max_eq_right (ht.trans hm),max_eq_left (max_le (hl.trans hm) (ht.trans hm)),
    max_eq_right hm]

end MatrixComplexity.TensorAttention
