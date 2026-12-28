import MatrixComplexityLean.EqualOuterCircuitGrowth
import MatrixComplexityLean.GrowthLimsup

/-! # Elementary bounds for natural-valued work functions -/

noncomputable section
namespace MatrixComplexity.AsymptoticCosts
open Filter

def NatUpper (f : ℕ → ℕ) (a : ℝ) := Admissible (fun n => (f n:ℝ)) a

namespace NatUpper
variable {f g : ℕ → ℕ} {a b : ℝ}
theorem add (hf : NatUpper f a) (hg : NatUpper g a) :
    NatUpper (fun n => f n + g n) a := by
  simpa [NatUpper] using Admissible.add hf hg

theorem mul (hf : NatUpper f a) (hg : NatUpper g b) :
    NatUpper (fun n => f n * g n) (a+b) := by
  simpa [NatUpper] using Admissible.mul hf hg (Eventually.of_forall fun n => Nat.cast_nonneg _)

theorem weaken (hf : NatUpper f a) (h : a ≤ b) : NatUpper f b := Admissible.weaken hf h
theorem reduce (hf : NatUpper f a) (h : ∀ᶠ n in atTop, g n ≤ f n) : NatUpper g a :=
  Admissible.reduce hf (h.mono fun _ he => Nat.cast_le.mpr he)
theorem const (c : ℕ) : NatUpper (fun _ => c) 0 :=
  (PowerGrowth.const (show 0 < (c:ℝ)+1 by positivity)).upper.reduce
    (Eventually.of_forall fun _ => by linarith)
theorem scale (c : ℕ) (hf : NatUpper f a) : NatUpper (fun n => c*f n) a := by
  simpa using (const c).mul hf
theorem right (hf : NatUpper f a) (c : ℕ) : NatUpper (fun n => f n*c) a := by
  simpa using hf.mul (const c)
theorem times (hf : NatUpper f a) (hg : NatUpper g 0) : NatUpper (fun n => f n*g n) a := by
  simpa using hf.mul hg
theorem pre (hf : NatUpper f 0) (hg : NatUpper g a) : NatUpper (fun n => f n*g n) a := by
  simpa using hf.mul hg
theorem pow (hf : NatUpper f 0) (k : ℕ) : NatUpper (fun n => f n ^ k) 0 := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa [pow_succ] using ih.times hf

theorem digits : NatUpper (fun n => Nat.clog 2 (n+1)) 0 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro ε he
  refine ⟨2/Real.log 2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ), eventually_log_pow_bound he zero_lt_one 1]
    with n hn hl
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : ((2:ℝ)^Nat.log 2 n) ≤ (n:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hlog
  have hc : Nat.clog 2 (n+1) ≤ Nat.log 2 n+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) _)
  simp only [pow_one,one_mul] at hl
  rw [zero_add,div_mul_eq_mul_div,le_div_iff₀ h2]
  have he' : (Nat.clog 2 (n+1):ℝ) ≤ (Nat.log 2 n:ℝ)+1 := by exact_mod_cast hc
  nlinarith [Real.log_le_log (by norm_num) hn']

theorem digits_of (hf : PowerGrowth (fun n => (f n:ℝ)) a) (ha : 0 < a) :
    NatUpper (fun n => Nat.clog 2 (f n+1)) 0 := by
  simpa [NatUpper] using Admissible.reindex digits hf ha

end NatUpper

theorem interval_limits {a b : ℝ} {f : ℕ → ℝ} (ha : 0 < a)
    (hl : LowerBound f a) (hu : Admissible f b) :
    a ≤ liminf (logRate f) atTop ∧
    liminf (logRate f) atTop ≤ limsup (logRate f) atTop ∧
    limsup (logRate f) atTop ≤ b := by
  have h1 : ∀ᶠ n in atTop, 1 ≤ f n := by
    filter_upwards [hl _ ha,eventually_ge_atTop 1] with n h hn
    simpa using h
  have hp := h1.mono (fun _ h => zero_lt_one.trans_le h)
  have h2 := hu.logRate_bounded hp
  have h3 : IsBoundedUnder (· ≥ ·) atTop (logRate f) := by
    apply isBoundedUnder_of_eventually_ge (a := 0)
    filter_upwards [h1,eventually_ge_atTop 1] with n h hn
    exact div_nonneg (Real.log_nonneg h) (Real.log_nonneg (by exact_mod_cast hn))
  refine ⟨?_,liminf_le_limsup h2 h3,hu.logExponent_le h1⟩
  apply le_of_forall_pos_le_add
  intro ε he
  rw [← sub_le_iff_le_add]
  apply le_liminf_of_le h2.isCoboundedUnder_ge
  filter_upwards [hl ε he,eventually_ge_atTop 2] with n h hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp' := zero_lt_one.trans hn'
  rw [logRate,le_div_iff₀ (Real.log_pos hn'),← Real.log_rpow hp']
  exact Real.log_le_log (by positivity) h

end MatrixComplexity.AsymptoticCosts
