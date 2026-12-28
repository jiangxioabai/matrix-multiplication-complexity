import MatrixComplexityLean.SeedExponent

/-! # Balancing respecting both caps and blocking losses -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Real DeltaRule.RectangularRankPowerProgram
variable {x' y' z' t g : ℝ}

theorem omega_convex (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx' : 0 ≤ x') (hy' : 0 ≤ y') (hz' : 0 ≤ z') (ht : 0 ≤ t) (hg : 0 ≤ g) :
    rankOmega (t*x+g*x') (t*y+g*y') (t*z+g*z') ≤
      t*rankOmega x y z + g*rankOmega x' y' z' := by
  rw [← omega_scale hx hy hz ht,← omega_scale hx' hy' hz' hg]
  exact subadd (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)

theorem omega_block (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : x ≤ x') (hb : y ≤ y') (hc : z ≤ z') :
    rankOmega x' y' z' ≤ rankOmega x y z + (x'-x + (y'-y) + (z'-z)) := by
  have a := sub_nonneg.mpr ha
  have b := sub_nonneg.mpr hb
  have c := sub_nonneg.mpr hc
  have h := subadd hx hy hz a b c
  rw [add_sub_cancel,add_sub_cancel,add_sub_cancel] at h
  linarith [omega_le_of_upper (weighted_entrywise a b c)]

/-- Logarithmic outer dimension, capped by its own ambient size. -/
def cut (P Q H : ℝ) := max (H-Q) (min P (H/2))

def optimum (P D Q H : ℝ) := rankOmega (cut P Q H) D (cut Q P H)

theorem cut_pos (hx : 0 ≤ x) (ht : 0 ≤ t) : 0 ≤ cut x z t :=
  le_max_of_le_right (le_min hx (by positivity))

theorem cut_mono (h : t ≤ g) : cut x z t ≤ cut x z g := by unfold cut; gcongr

theorem cut_cap (ht : t ≤ x+z) : cut x z t ≤ x :=
  max_le (by linarith) (min_le_left _ _)

theorem cut_sum (ht : t ≤ x+z) : cut x z t + cut z x t = t := by
  simp only [cut,max_def,min_def]
  split_ifs <;> linarith

theorem cut_scaled (hg : 0 ≤ g) : cut (g*x) (g*z) (g*t) = g*cut x z t := by
  rw [cut,cut, mul_max_of_nonneg _ _ hg,mul_min_of_nonneg _ _ hg,mul_sub,mul_div_assoc]

theorem balanced {a b : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hb : 0 ≤ b)
    (hap : a ≤ x) (hbq : b ≤ z) :
    optimum x y z (a+b) ≤ rankOmega a y b := by
  have hsum := cut_sum (add_le_add hap hbq)
  have hs : min a b ≤ cut x z (a+b) ∧ cut x z (a+b) ≤ max a b := by
    simp only [cut,max_def,min_def]
    split_ifs <;> constructor <;> linarith
  obtain ⟨t,ht,hu,hx⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t*a+(1-t)*b = cut x z (a+b) := by
    by_cases h : a=b
    · subst b
      simp only [min_self,max_self] at hs
      exact ⟨1,zero_le_one,le_rfl,by linarith⟩
    refine ⟨(cut x z (a+b)-b)/(a-b),?_⟩
    rcases lt_or_gt_of_ne h with he|he
    · rw [min_eq_left he.le,max_eq_right he.le] at hs
      have hn := sub_neg.mpr he
      exact ⟨div_nonneg_of_nonpos (by linarith) hn.le,(div_le_iff_of_neg hn).mpr (by linarith),
        by field_simp; ring⟩
    · rw [min_eq_right he.le,max_eq_left he.le] at hs
      have hn := sub_pos.mpr he
      exact ⟨div_nonneg (by linarith) hn.le,(div_le_iff₀ hn).mpr (by linarith),
        by field_simp; ring⟩
  have h := omega_convex ha hy hb hb hy ha ht (sub_nonneg.mpr hu)
  rw [hx,show t*y+(1-t)*y=y by ring,show t*b+(1-t)*a=cut z x (a+b) by linarith,
    rankOmega_symm b y a] at h
  unfold optimum
  exact h.trans_eq (by ring)

theorem optimum_mono (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hg : 0 ≤ g) (ht : t ≤ g) :
    optimum x y z t ≤ optimum x y z g :=
  omega_le (cut_mono ht) le_rfl (cut_mono ht) (cut_pos hx hg) hy (cut_pos hz hg)

theorem optimum_block (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (h : t ≤ g) (hp : g ≤ x+z) (hd : y ≤ y') :
    optimum x y' z g ≤ optimum x y z t + (g-t) + (y'-y) := by
  have h1 := cut_sum hp
  have h2 := cut_sum (ht := h.trans hp)
  unfold optimum
  linarith [omega_block (cut_pos (z:=z) hx ht) hy (cut_pos (z:=x) hz ht) (cut_mono h) hd (cut_mono h)]

theorem optimum_scale (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t) (hg : 0 ≤ g) :
    optimum (g*x) (g*y) (g*z) (g*t) = g * optimum x y z t := by
  rw [optimum,optimum,cut_scaled hg,cut_scaled hg,omega_scale (cut_pos hx ht) hy (cut_pos hz ht) hg]

end MatrixComplexity.LimitedRandomness
