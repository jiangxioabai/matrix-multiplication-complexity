import MatrixComplexityLean.GrowthCalculus

/-! # The limsup convention for work exponents -/

noncomputable section

namespace MatrixComplexity.AsymptoticCosts

open Filter
open scoped Topology

def logRate (f : ℕ → ℝ) (n : ℕ) := Real.log (f n) / Real.log (n:ℝ)
def logExponent (f : ℕ → ℝ) := limsup (logRate f) atTop

variable {f g : ℕ → ℝ} {a b c : ℝ}

theorem logRate_le {n : ℕ} (hn : 1 < n) (hf : 0 < f n) :
    logRate f n ≤ a ↔ f n ≤ (n:ℝ)^a := by
  have h : 1 < (n:ℝ) := by exact_mod_cast hn
  have h' := zero_lt_one.trans h
  rw [logRate, div_le_iff₀ (Real.log_pos h), ← Real.log_rpow h', Real.log_le_log_iff hf
    (Real.rpow_pos_of_pos h' _)]

theorem Admissible.logRate_bounded (hf : Admissible f a) (hpos : ∀ᶠ n in atTop, 0 < f n) :
    IsBoundedUnder (· ≤ ·) atTop (logRate f) := by
  apply isBoundedUnder_of_eventually_le (a := a+1)
  filter_upwards [hpos, eventually_le_rpow_of_admissible hf zero_lt_one, eventually_ge_atTop 2]
    with n hp h hn
  exact (logRate_le hn hp).mpr h

theorem Admissible.at_logExponent (hf : Admissible f a) (hpos : ∀ᶠ n in atTop, 0 < f n) :
    Admissible f (logExponent f) := by
  intro ε hε
  have h := eventually_lt_of_limsup_lt (show limsup (logRate f) atTop < logExponent f + ε from
    lt_add_of_pos_right _ hε) (hf.logRate_bounded hpos)
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [h,hpos,eventually_ge_atTop 2] with n hh hp hn
  rw [one_mul]
  exact (logRate_le hn hp).mp hh.le

theorem Admissible.logExponent_le (hf : Admissible f a) (hpos : ∀ᶠ n in atTop, 1 ≤ f n) :
    logExponent f ≤ a := by
  have hc : IsBoundedUnder (· ≥ ·) atTop (logRate f) := by
    apply isBoundedUnder_of_eventually_ge (a := 0)
    filter_upwards [hpos,eventually_ge_atTop 1] with n hp hn
    exact div_nonneg (Real.log_nonneg hp) (Real.log_nonneg (by exact_mod_cast hn))
  apply le_of_forall_pos_le_add
  intro ε hε
  apply limsup_le_of_le hc.isCoboundedUnder_le
  filter_upwards [hpos, eventually_le_rpow_of_admissible hf hε, eventually_ge_atTop 2] with n hp he hn
  exact (logRate_le hn (zero_lt_one.trans_le hp)).mpr he

theorem LowerBound.le_logExponent (hl : LowerBound f b) (hu : Admissible f a) :
    b ≤ logExponent f := by
  have hp : ∀ᶠ n in atTop, 0 < f n := by
    filter_upwards [hl _ zero_lt_one, eventually_ge_atTop 1] with n hn h1
    exact (Real.rpow_pos_of_pos (show 0 < (n:ℝ) by exact_mod_cast h1) _).trans_le hn
  exact le_of_lowerBound_of_admissible hl (hu.at_logExponent hp)

theorem logExponent_of_reduction (hg : Admissible g a) (hf : ∀ᶠ n in atTop, 1 ≤ f n)
    (hp : ∀ᶠ n in atTop, 0 < g n) (hc : 0 < c) (h : ∀ᶠ n in atTop, f n ≤ c*g n) :
    logExponent f ≤ logExponent g :=
  (((hg.at_logExponent hp).scale hc).reduce h).logExponent_le hf

end MatrixComplexity.AsymptoticCosts
