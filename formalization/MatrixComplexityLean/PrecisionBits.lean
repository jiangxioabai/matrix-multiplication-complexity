import MatrixComplexityLean.PrecisionTransfer

/-! # Bit counts and logarithmic overhead at power scales -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}

open AsymptoticCosts DeltaRule Real
variable {c α : ℝ} {u : ℕ → ℝ}

theorem bits_bound (hn : (2:ℝ) ≤ n) (he : 0 < ε) (hu : ε < 1) :
    1 ≤ (precisionBits n ε:ℝ) ∧
    (precisionBits n ε:ℝ) ≤ (7*log n + log (1/ε)) / log 2 := by
  have hp : 0 < (n:ℝ) := by linarith
  have hl := log_le_log (by norm_num : (0:ℝ)<2) hn
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have hε := log_nonneg ((one_le_div he).mpr hu.le)
  have hx : log (2*(n:ℝ)/(ε/rescale n)) = 3*log 2 + 3*log n + log (1/ε) := by
    rw [show 2*(n:ℝ)/(ε/rescale n) = (2*(n:ℝ))^3*(1/ε) by
      unfold rescale; field_simp <;> ring,log_mul (by positivity) (by positivity),log_pow,
      log_mul (by norm_num) hp.ne']
    push_cast
    ring
  rw [precisionBits,bits,hx]
  have h : 1 ≤ (3*log 2 + 3*log n + log (1/ε))/log 2 :=
    (le_div_iff₀ h₂).mpr (by linarith)
  refine ⟨h.trans (Nat.le_ceil _), (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans ?_⟩
  rw [le_div_iff₀ h₂,add_mul,div_mul_cancel₀ _ h₂.ne']
  linarith

theorem log_power (k : ℕ) : Admissible (fun n => log (n:ℝ)^k) 0 := by
  intro ε hε
  exact ⟨1,one_pos,by simpa using eventually_log_pow_bound hε one_pos k⟩

theorem bits_growth (ha : 0 ≤ α) (he : ∀ᶠ n in atTop, 0 < u n ∧ u n < 1)
    (h : Admissible (fun n => log (1/u n)) α) :
    NatUpper (fun n => precisionBits n (u n)) α := by
  have hl : Admissible (fun n => log (n:ℝ)) 0 := by simpa using log_power 1
  apply ((hl.weaken ha |>.scale (show (0:ℝ)<7 by norm_num)).add h |>.scale
    (inv_pos.mpr (log_pos (by norm_num : (1:ℝ)<2)))).reduce
  filter_upwards [eventually_ge_atTop 2,he] with n hn hu
  simpa [div_eq_inv_mul] using (bits_bound (by exact_mod_cast hn : (2:ℝ) ≤ n) hu.1 hu.2).2

theorem log_bill {l : ℕ → ℕ} (hl : NatUpper l α)
    (hp : ∀ᶠ n in atTop, 1 ≤ (l n:ℝ)) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ log (2*n*l n) ∧ log (2*n*l n) ≤ (α+3)*log n := by
  filter_upwards [eventually_le_rpow_of_admissible hl one_pos,hp,eventually_ge_atTop 2]
    with n h hn hn'
  have h₁ : (2:ℝ) ≤ n := by exact_mod_cast hn'
  have h₂ : 0 < (n:ℝ) := by linarith
  have h₃ : 0 < (l n:ℝ) := by linarith
  have he := log_le_log h₃ h
  rw [log_rpow h₂] at he
  constructor
  · exact log_nonneg (by nlinarith)
  rw [log_mul (by positivity) h₃.ne',log_mul (by norm_num) h₂.ne']
  linarith [log_le_log (by norm_num : (0:ℝ) < 2) h₁]

theorem bit_upper (q : Q19 b) (ha : 0 ≤ α)
    (he : ∀ᶠ n in atTop, 0 < u n ∧ u n < 1) (h : Admissible (fun n => log (1/u n)) α) :
    NatUpper (fun n => cost (cube (Inputs n n)) (u n)) (2+α) := by
  obtain ⟨C,hC,hq⟩ := cube_upper q
  have hb := bits_growth ha he h
  have ht := log_bill hb (by
    filter_upwards [he,eventually_ge_atTop 2] with n h hn
    exact (bits_bound (by exact_mod_cast hn) h.1 h.2).1)
  have hs : Admissible (fun n => (n:ℝ)^2) 2 := by simpa using (PowerGrowth.nat.pow 2).upper
  have hw := hs.mul (show Admissible _ α from hb) (Eventually.of_forall fun n => Nat.cast_nonneg _)
  have hp : Admissible (fun n => log (2*n*precisionBits n (u n))^b) 0 := by
    apply ((log_power b).scale (show 0 < (α+3)^b by positivity)).reduce
    filter_upwards [ht] with n hn
    rw [← mul_pow]
    exact pow_le_pow_left₀ hn.1 hn.2 _
  have hm := (hw.mul hp (ht.mono fun _ h => pow_nonneg h.1 _)).scale hC
  rw [add_zero] at hm
  apply (hm.add ((hs.scale (show (0:ℝ)<8 by norm_num)).weaken (by linarith))).reduce
  filter_upwards [he,eventually_ge_atTop 2] with n hu hn
  exact hq n hn _ hu.1 hu.2

end MatrixComplexity.AttentionPrecision
