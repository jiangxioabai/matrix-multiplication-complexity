import MatrixComplexityLean.PrecisionBits
import MatrixComplexityLean.PrecisionFixed

/-! # Subpower precision, inverse polynomial error and the intermediate regime -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}

open AsymptoticCosts DeltaRule Real
variable {c α : ℝ} {u : ℕ → ℝ}

theorem tanh_exists (he : 0 < η) (hu : η < 1) :
    ∃ l : ℕ, η < tanh ((l:ℝ)/2) := by
  obtain ⟨l,hl⟩ := exists_nat_gt ((η+1)/(1-η))
  refine ⟨l,?_⟩
  rw [tanh_ratio,lt_div_iff₀ (by positivity)]
  have h := hl.trans (show (l:ℝ) < exp l by linarith [add_one_le_exp (l:ℝ)])
  rw [div_lt_iff₀ (by linarith)] at h
  nlinarith

theorem quadratic (he : 0 < η) (hu : η < 1) (h : ∀ᶠ n in atTop, 0 < u n ∧ u n ≤ η) :
    LowerBound (fun n => (cost (cube (Inputs n n)) (u n):ℝ)) 2 := by
  obtain ⟨l,hl⟩ := tanh_exists he hu
  apply lowerBound_of_scaled_bound (by norm_num : (0:ℝ)<4)
  filter_upwards [h,eventually_ge_atTop (2*l+2)] with n hn hu'
  have hh := theorem_3_3 (by omega : 2 ≤ n) (by omega : l ≤ n) hn.1 hn.2 hl
  have ha : n ≤ 2*(n-l) := by omega
  rw [show (2:ℝ) = (↑(2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact_mod_cast (show n^2 ≤ 4*cost (cube (Inputs n n)) (u n) by
    nlinarith [Nat.mul_le_mul_left n ha])

theorem coarse (q : Q19 b) (he : 0 < η) (hu : η < 1)
    (h : ∀ᶠ n in atTop, 0 < u n ∧ u n ≤ η) (hb : Admissible (fun n => log (1/u n)) 0) :
    PowerGrowth (fun n => (cost (cube (Inputs n n)) (u n):ℝ)) 2 := by
  have ht := bit_upper q le_rfl (h.mono fun _ hh => ⟨hh.1,hh.2.trans_lt hu⟩) hb
  rw [add_zero] at ht
  exact ⟨ht,quadratic he hu h⟩

theorem inverse_poly (q : Q19 b) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      let w := cost (cube (Inputs n n)) ((n:ℝ)^(-c))
      n*(n-1) ≤ 2*w ∧ (w:ℝ) ≤ K*n^2*log n^(b+1) := by
  let ε (n : ℕ) := (n:ℝ)^(-c)
  have ht : 0 < tanh (1/2) := by
    rw [tanh_ratio]
    exact div_pos (sub_pos.mpr (one_lt_exp_iff.mpr one_pos)) (by positivity)
  have he : ∀ᶠ n in atTop, 0 < ε n ∧ ε n < tanh (1/2) := by
    filter_upwards [eventually_gt_atTop 0,((tendsto_rpow_neg_atTop hc).comp
      tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds ht)] with n hn hu
    exact ⟨by unfold ε; positivity,hu⟩
  have hp : ∀ᶠ n in atTop, 0 < ε n ∧ ε n < 1 :=
    he.mono fun _ h => ⟨h.1,h.2.trans (tanh_lt_one _)⟩
  have hx : ∀ᶠ n : ℕ in atTop, log (1/ε n) = c*log n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [ε,log_rpow (by positivity : 0 < (n:ℝ))]
  have hd : Admissible (fun n => log (1/ε n)) 0 :=
    ((show Admissible (fun n => log (n:ℝ)) 0 by simpa using log_power 1).scale hc).reduce
      (hx.mono fun _ h => h.le)
  have hm := log_bill (bits_growth le_rfl hp hd) (by
    filter_upwards [hp,eventually_ge_atTop 2] with n h hn
    exact (bits_bound (by exact_mod_cast hn) h.1 h.2).1)
  obtain ⟨C,hC,h⟩ := cube_upper q
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  let D := (7+c)/log 2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨C*D*3^b+8,by positivity,?_⟩
  filter_upwards [he,hp,hx,hm,eventually_log_ge 1,eventually_ge_atTop 2] with n hn hp' hx' hm' hl hu
  have hl' : 0 < log (n:ℝ) := by linarith
  have ha := (bits_bound (by exact_mod_cast hu : (2:ℝ) ≤ n) hp'.1 hp'.2).2
  rw [hx',show (7*log n+c*log n)/log 2=D*log n by unfold D;ring] at ha
  rw [zero_add] at hm'
  refine ⟨theorem_3_3 hu (by omega : 1 ≤ n) hn.1 le_rfl (by simpa using hn.2),?_⟩
  apply (h n hu _ hp'.1 hp'.2).trans
  have hw := mul_le_mul (mul_le_mul_of_nonneg_left ha (sq_nonneg (n:ℝ)))
    (pow_le_pow_left₀ hm'.1 hm'.2 b) (pow_nonneg hm'.1 _) (by positivity)
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hw hC.le)
    (le_mul_of_one_le_right (by positivity : 0 ≤ 8*(n:ℝ)^2) (one_le_pow₀ hl (n:=b+1))))
  exact le_of_eq (by rw [mul_pow,pow_succ]; ring)

theorem intermediate (q : Q19 b) (ha : 0 < α) :
    NatUpper (fun n => cost (cube (Inputs n n)) ((2:ℝ)^(-((n:ℝ)^α)))) (2+α) := by
  apply bit_upper q ha.le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact ⟨by positivity,rpow_lt_one_of_one_lt_of_neg (by norm_num) (by simp; positivity)⟩
  apply ((PowerGrowth.nat.rpow α).upper.scale (log_pos (by norm_num : (1:ℝ)<2))) |>.weaken
    (show 1*α ≤ α by simp) |>.reduce
  filter_upwards with n
  simp [log_rpow (by norm_num : (0:ℝ)<2),mul_comm]

end MatrixComplexity.AttentionPrecision
