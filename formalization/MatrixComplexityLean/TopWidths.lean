import MatrixComplexityLean.TopPromise
import MatrixComplexityLean.TopSquareList

/-! # Width regimes for the optimal prediction cost -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open AsymptoticCosts DeltaRule

variable {n d : ℕ} {a : ℝ} {rat : Bool}

theorem widths (ha : 0 < a) (hu : a ≤ 1) :
    ∀ᶠ n in atTop, 32 ≤ side a n ∧ side a n ≤ n := by
  filter_upwards [(side_growth ha.le).tendsto ha |>.eventually (eventually_ge_atTop 32),
    eventually_ge_atTop 1] with n h hn
  refine ⟨by exact_mod_cast h, Nat.ceil_le.mpr ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hu).trans_eq (Real.rpow_one _)

theorem lower_width (hd : 32 ≤ d) (hn : d ≤ n) :
    charge n d ≤ factor*2*topWork true n n d := by
  letI : NeZero n := ⟨by omega⟩
  rw [top_eq]
  obtain ⟨c,hc⟩ := work_attained (scan_upper true n n d univ).fits
  exact (rational_tests (task_predict ..) hc hd hn).2

theorem extended_width (wilkie : Wilkie)
    (rat : Bool) (hd : 32 ≤ d) (hn : d ≤ n) :
    charge n d ≤ factor*12*topWork rat n n d := by
  letI : NeZero n := ⟨by omega⟩
  rw [top_eq]
  obtain ⟨c,T,_,hs,hw,_⟩ := work_attained (scan_upper rat n n d univ).fits
  obtain ⟨P,hp,x,hx,hh⟩ := extended_paths wilkie (task_predict ..) hs hd hn
  refine hh.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by have := factor_pos; positivity))
  exact P.program.nonlinear_le_work.trans ((Nat.le_add_right ..).trans (hw _ hp _ trivial hx))

theorem charge_eq (hn : 0 < n) : charge n n = (n:ℝ)^ω := by
  unfold charge
  rw [mul_comm,← Real.rpow_add_one (show (n:ℝ) ≠ 0 by positivity),sub_add_cancel]

theorem square_growth :
    SharpGrowth (fun n => topWork true n n n) ω := by
  refine ⟨?_,factor*2,by have := factor_pos; positivity,?_⟩
  · have h := top_upper zero_le_one zero_le_one zero_le_one true
    simpa only [side_unit] using h
  filter_upwards [eventually_ge_atTop 32] with n hn
  rw [← charge_eq (by omega)]
  exact lower_width hn le_rfl

theorem square_specialization (h : ω = 9/4) :
    PowerGrowth (fun n => topWork true n n n) (9/4) ∧
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, (n:ℝ)^(9/4-ε) ≤ topWork true n n n := by
  rw [← h]
  exact ⟨square_growth.power,square_growth.power.lower⟩

theorem square_extended (wilkie : Wilkie) :
    SharpGrowth (fun n => topWork false n n n) ω := by
  refine ⟨?_,factor*12,by have := factor_pos; positivity,?_⟩
  · have h := top_upper zero_le_one zero_le_one zero_le_one false
    simpa only [side_unit] using h
  filter_upwards [eventually_ge_atTop 32] with n hn
  rw [← charge_eq (by omega)]
  exact extended_width wilkie false hn le_rfl

def predictionRate (a : ℝ) := logRate (fun n => topWork true n n (side a n))

theorem width_interval (ha : 0 < a) (hu : a ≤ 1) :
    1+a*(ω-1) ≤ liminf (predictionRate a) atTop ∧
    liminf (predictionRate a) atTop ≤ limsup (predictionRate a) atTop ∧
    limsup (predictionRate a) atTop ≤ rankOmega 1 a 1 := by
  have hh := PowerGrowth.nat.mul ((side_growth ha.le).rpow (ω-1))
  have he : 0 < ω-1 := by linarith [two_le_omega]
  apply interval_limits (by positivity)
  · apply hh.lower.transfer (show 0 < factor*2 by have := factor_pos; positivity)
    filter_upwards [widths ha hu] with n h using lower_width h.1 h.2
  · simpa using top_upper zero_le_one zero_le_one ha.le true

theorem near_square {d : ℕ → ℕ} (hd : PowerGrowth (fun n => (d n:ℝ)) 1)
    (hn : ∀ᶠ n in atTop, d n ≤ n) :
    PowerGrowth (fun n => topWork true n n (d n)) ω := by
  have hl := PowerGrowth.nat.mul (hd.rpow (ω-1))
  rw [one_mul,add_comm,sub_add_cancel] at hl
  refine ⟨?_,hl.lower.transfer (show 0 < factor*2 by have := factor_pos; positivity) ?_⟩
  · have hu : NatUpper (fun n => rectWork n n n) ω := by
      simpa [ω,NatUpper] using (score_rate zero_le_one).upper
    refine Admissible.reduce (hu.add (NatUpper.weaken squareRate.upper two_le_omega)) ?_
    filter_upwards [hn] with n h
    have hm : rectWork n (d n) n ≤ rectWork n n n := rectWork_mono le_rfl h le_rfl
    rw [Nat.cast_add,Nat.cast_mul]
    exact (scan_work ..).trans (add_le_add (Nat.cast_le.mpr hm) le_rfl)
  filter_upwards [hn,(hd.tendsto zero_lt_one).eventually (eventually_ge_atTop 32)] with n h h'
  exact lower_width (by exact_mod_cast h') h

end MatrixComplexity.BatchedTop1
