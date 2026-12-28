import MatrixComplexityLean.MemoryAmplification
import MatrixComplexityLean.MemoryFinite
import MatrixComplexityLean.GrowthLimsup

/-! # Growth rates of the deficit, the cost floor and the projection overhead -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open CircuitWork AsymptoticCosts DeltaRule Functional Filter
open scoped Topology
variable {a b x y : ℝ} {M : ℕ → ℕ}

def effective (M : ℕ → ℕ) (n : ℕ) : ℝ := Real.sqrt (max 1 (deficit n (M n)) : ℕ)
def rate (M : ℕ → ℕ) (n : ℕ) :=
  Real.log (max 1 (deficit n (M n)) : ℕ) / (2*Real.log (n:ℝ))
def cost (a : ℝ) (M : ℕ → ℕ) (n : ℕ) : ℝ := Cback n (side a n) (M n)
def tradeoff (a b : ℝ) := max 2 (rankOmega b a b)

theorem effective_sq (M : ℕ → ℕ) (n : ℕ) :
    (effective M n)^2 = (max 1 (deficit n (M n)) : ℕ) :=
  Real.sq_sqrt (Nat.cast_nonneg _)

theorem effective_ge (M : ℕ → ℕ) (n : ℕ) : 1 ≤ effective M n := by
  unfold effective
  exact Real.one_le_sqrt.mpr (by exact_mod_cast le_max_left 1 (deficit n (M n)))

theorem effective_le (M : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) : effective M n ≤ n := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  have h : max 1 (deficit n (M n)) ≤ n^2 := by
    unfold deficit
    rw [pow_two]
    exact max_le (by nlinarith) ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  exact_mod_cast h

theorem effective_upper (M : ℕ → ℕ) : Admissible (effective M) 1 :=
  PowerGrowth.nat.upper.reduce ((eventually_ge_atTop (1:ℕ)).mono fun _ => effective_le M)

theorem effective_lower (M : ℕ → ℕ) : LowerBound (effective M) 0 := by
  apply lowerBound_of_scaled_bound zero_lt_one
  simpa using (Eventually.of_forall (effective_ge M) :
    ∀ᶠ n in atTop, 1 ≤ effective M n)

theorem rate_eq (M : ℕ → ℕ) : rate M = logRate (effective M) := by
  ext n
  rw [rate,logRate,effective,Real.log_sqrt (Nat.cast_nonneg _)]
  ring

theorem effective_growth (M : ℕ → ℕ) :
    Tendsto (rate M) atTop (𝓝 b) ↔ PowerGrowth (effective M) b := by
  rw [rate_eq]
  refine ⟨fun h => ?_,fun h => tendsto_logRatio_of_upper_lower h.upper h.lower⟩
  apply PowerGrowth.iff_error.mpr
  refine ⟨fun n => logRate (effective M) n - b,by simpa using h.sub_const b,?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [add_sub_cancel,logRate,Real.rpow_def_of_pos (by positivity),mul_div_cancel₀ _
    (Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)).ne',Real.exp_log
      (zero_lt_one.trans_le (effective_ge M n))]

theorem effective_exp (M : ℕ → ℕ) :
    0 ≤ logExponent (effective M) ∧ logExponent (effective M) ≤ 1 :=
  ⟨(effective_lower M).le_logExponent (effective_upper M),
    (effective_upper M).logExponent_le (Eventually.of_forall (effective_ge M))⟩

theorem cost_ge (a : ℝ) (M : ℕ → ℕ) :
    ∀ᶠ n in atTop, 1 ≤ cost a M n ∧ (n:ℝ)^2 ≤ 4 * cost a M n := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h := quadratic_floor (show 1 ≤ n by omega) (side_pos a (show 0 < n by omega)) (M n)
  have he : n*(n-1) + n = n*n := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  unfold cost
  have h' : 1 ≤ Cback n (side a n) (M n) ∧ n^2 ≤ 4*Cback n (side a n) (M n) :=
    ⟨by nlinarith,by nlinarith⟩
  exact_mod_cast h'

theorem cost_floor (a : ℝ) (M : ℕ → ℕ) :
    LowerBound (cost a M) 2 := by
  apply lowerBound_of_scaled_bound (by norm_num : (0:ℝ) < 4)
  filter_upwards [cost_ge a M] with n hn
  rw [Real.rpow_two]
  exact hn.2

theorem bounds_log (n : ℕ) (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n:ℝ) := by
  rw [← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hn)

theorem dyadic_upper : Admissible (fun n => ((1+Nat.log 2 n : ℕ):ℝ)) 0 := by
  intro ε hε
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [eventually_log_pow_bound hε h2 1,eventually_ge_atTop 1] with n hn hn'
  rw [pow_one] at hn
  push_cast
  rw [zero_add]
  have h : (Nat.log 2 n : ℝ) ≤ (n:ℝ)^ε := le_of_mul_le_mul_right
    ((bounds_log n hn').trans (hn.trans_eq (mul_comm _ _))) h2
  linarith [Real.one_le_rpow (show (1:ℝ) ≤ n by exact_mod_cast hn') hε.le]

theorem repeat_upper : Admissible (fun n => (repetitions (n^2):ℝ)) 0 := by
  intro ε hε
  refine ⟨40,by norm_num,?_⟩
  filter_upwards [eventually_log_pow_bound hε zero_lt_one 1,eventually_ge_atTop 1] with n hn hn'
  have hp : 0 < (n:ℝ) := by positivity
  have h1 := Real.one_le_rpow (show (1:ℝ) ≤ n by exact_mod_cast hn') hε.le
  have h2 := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn')
  have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [pow_one,one_mul] at hn
  simp only [repetitions,Nat.cast_pow,Real.log_mul (by norm_num : (2:ℝ) ≠ 0)
    (by positivity : ((n:ℝ)^2)^2 ≠ 0),Real.log_pow,zero_add]
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  push_cast
  linarith

theorem repeat_mono {u v : ℕ} (hu : 1 ≤ u) (hv : u ≤ v) : repetitions u ≤ repetitions v := by
  unfold repetitions
  gcongr

end MatrixComplexity.MemoryRecomputationAttention
