import MatrixComplexityLean.AsymptoticCosts

/-!
# Power growth from matching exponent bounds

A constant factor in a finite lower bound and a hidden constant in the
admissible upper bound can both be absorbed by any positive exponent slack.
Matching estimates give the literal representation `N^(γ + o(1))`.
-/

namespace MatrixComplexity.AsymptoticCosts

open Filter
open scoped Topology

private theorem eventually_cast_one_lt : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  exact_mod_cast (show 1 < n from hn)

/-- A positive constant factor in a finite power lower bound changes only
the exponent slack. -/
theorem lowerBound_of_scaled_bound {cost : ℕ → ℝ} {γ C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ γ ≤ C * cost n) : LowerBound cost γ := by
  intro ε hε
  have hlarger : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [h, eventually_cast_one_lt, tendsto_atTop.mp hlarger C] with n hn hN hlarge
  have hp : 0 < (n : ℝ) := zero_lt_one.trans hN
  refine le_of_mul_le_mul_left ?_ hC
  calc
    C * (n : ℝ) ^ (γ - ε) ≤ (n : ℝ) ^ ε * (n : ℝ) ^ (γ - ε) :=
      mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hp.le _)
    _ = (n : ℝ) ^ γ := by
      rw [← Real.rpow_add hp]
      congr 1
      linarith
    _ ≤ C * cost n := hn

/-- The constant in an admissible upper bound is absorbed using half of the
chosen positive exponent slack. -/
theorem eventually_le_rpow_of_admissible {cost : ℕ → ℝ} {γ : ℝ}
    (h : Admissible cost γ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, cost n ≤ (n : ℝ) ^ (γ + ε) := by
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨C, _, hbound⟩ := h δ hδ
  have hlarger : Tendsto (fun n : ℕ => (n : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hbound, eventually_cast_one_lt, tendsto_atTop.mp hlarger C] with n hn hN hlarge
  have hp : 0 < (n : ℝ) := zero_lt_one.trans hN
  calc
    cost n ≤ C * (n : ℝ) ^ (γ + δ) := hn
    _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (γ + δ) :=
      mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hp.le _)
    _ = (n : ℝ) ^ (γ + ε) := by
      rw [← Real.rpow_add hp]
      congr 1
      dsimp [δ]
      linarith

/-- Matching asymptotic bounds imply convergence of the logarithmic growth
rate. In particular the cost is eventually positive. -/
theorem tendsto_logRatio_of_upper_lower {cost : ℕ → ℝ} {γ : ℝ}
    (hupper : Admissible cost γ) (hlower : LowerBound cost γ) :
    Tendsto (fun n : ℕ => Real.log (cost n) / Real.log (n : ℝ)) atTop (𝓝 γ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hh : 0 < ε / 2 := half_pos hε
  filter_upwards [hlower (ε / 2) hh, eventually_le_rpow_of_admissible hupper hh,
    eventually_cast_one_lt] with n hmin hmax hN
  have hp : 0 < (n : ℝ) := zero_lt_one.trans hN
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos hN
  have hc : 0 < cost n := (Real.rpow_pos_of_pos hp _).trans_le hmin
  have hlogmin := Real.log_le_log (Real.rpow_pos_of_pos hp _) hmin
  have hlogmax := Real.log_le_log hc hmax
  rw [Real.log_rpow hp] at hlogmin hlogmax
  have hlo := (le_div_iff₀ hl).mpr hlogmin
  have hhi := (div_le_iff₀ hl).mpr hlogmax
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Matching upper and lower exponents give an error sequence tending to zero
in the exponent itself. -/
theorem exists_tendsto_zero_rpow_of_upper_lower {cost : ℕ → ℝ} {γ : ℝ}
    (hupper : Admissible cost γ) (hlower : LowerBound cost γ) :
    ∃ error : ℕ → ℝ, Tendsto error atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, cost n = (n : ℝ) ^ (γ + error n) := by
  let error := fun n : ℕ => Real.log (cost n) / Real.log (n : ℝ) - γ
  have hconstant : Tendsto (fun _ : ℕ => γ) atTop (𝓝 γ) := tendsto_const_nhds
  refine ⟨error, ?_, ?_⟩
  · simpa only [error, sub_self] using (tendsto_logRatio_of_upper_lower hupper hlower).sub hconstant
  · filter_upwards [eventually_cast_one_lt, hlower 1 zero_lt_one] with n hN hcost
    have hp : 0 < (n : ℝ) := zero_lt_one.trans hN
    have hc : 0 < cost n := (Real.rpow_pos_of_pos hp _).trans_le hcost
    have he : γ + error n = Real.log (cost n) / Real.log (n : ℝ) := by
      dsimp [error]
      linarith
    rw [he, Real.rpow_def_of_pos hp, mul_comm, div_mul_cancel₀ _ (Real.log_pos hN).ne', Real.exp_log hc]

end MatrixComplexity.AsymptoticCosts
