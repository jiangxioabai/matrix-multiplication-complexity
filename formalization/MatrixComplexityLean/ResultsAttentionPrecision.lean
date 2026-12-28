import MatrixComplexityLean.PrecisionHigh

/-! # The Arithmetic Cost of Precision in One-Channel Softmax Attention
The two high-precision theorems do not require a numerical value of the
square exponent. Only the last specialization uses that input. -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}

open AsymptoticCosts DeltaRule Real
variable {c α : ℝ} {u : ℕ → ℝ}


open Hessian Oscillation

theorem inverse_exponent (q : Q19 b) (hc : 0 < c) :
    PowerGrowth (fun n => (cost (cube (Inputs n n)) ((n:ℝ)^(-c)):ℝ)) 2 := by
  have h : ∀ᶠ n : ℕ in atTop, 0 < (n:ℝ)^(-c) ∧ (n:ℝ)^(-c) ≤ 1/2 := by
    filter_upwards [eventually_gt_atTop 0,((tendsto_rpow_neg_atTop hc).comp
      tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn he
    exact ⟨by positivity,le_of_lt he⟩
  apply coarse q (by norm_num : (0:ℝ)<1/2) (by norm_num) h
  apply ((show Admissible (fun n => log (n:ℝ)) 0 by simpa using log_power 1).scale hc).reduce
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [log_rpow (by positivity : 0 < (n:ℝ))]

theorem table_interval (q : Q19 b) (ha : 0 < α) :
    let w := fun n => cost (cube (Inputs n n)) ((2:ℝ)^(-((n:ℝ)^α)))
    LowerBound (fun n => (w n:ℝ)) 2 ∧ NatUpper w (min (2+α) (rankOmega 1 1 1)) := by
  have he : ∀ᶠ n : ℕ in atTop, 0 < (2:ℝ)^(-((n:ℝ)^α)) ∧ (2:ℝ)^(-((n:ℝ)^α)) ≤ 1/2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have ht : (1:ℝ) ≤ (n:ℝ)^α := one_le_rpow (by exact_mod_cast hn) ha.le
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    exact ⟨by positivity,by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht)⟩
  refine ⟨quadratic (by norm_num : (0:ℝ)<1/2) (by norm_num) he,?_⟩
  rcases le_total (2+α) (rankOmega 1 1 1) with hl|hl
  · rw [min_eq_left hl]; exact intermediate q ha
  · rw [min_eq_right hl]
    apply high_upper zero_le_one
    filter_upwards [eventually_gt_atTop 0] with n hn
    letI : NeZero n := ⟨hn.ne'⟩
    rw [side_unit]
    exact (exact_approx _ (by positivity)).bound

def SquareValue : Prop := rankOmega 1 1 1 = 9/4

theorem numeric (q : Q19 b) (hc : 0 < c) (sq : SquareValue)
    (ar : Arcs) (kh : Khovanskii) (hz : Heintz)
    (he : ∀ᶠ n in atTop, 0 < u n ∧ u n ≤ threshold n) :
    PowerGrowth (fun n => (cost (cube (Inputs n n)) (u n):ℝ)) (9/4) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (cost (cube (Inputs n n)) ((n:ℝ)^(-c)):ℝ)
      ≤ C*(n:ℝ)^(rankOmega 1 1 1-1/8) := by
  unfold SquareValue at sq
  refine ⟨sq ▸ high ar kh hz he,?_⟩
  rw [sq,show (9/4:ℝ)-1/8 = 2+1/8 by norm_num]
  exact (inverse_exponent q hc).upper _ (by norm_num)

end MatrixComplexity.AttentionPrecision
