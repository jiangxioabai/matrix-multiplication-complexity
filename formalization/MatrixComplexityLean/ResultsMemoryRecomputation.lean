import MatrixComplexityLean.MemoryFormula
import MatrixComplexityLean.MemorySavings

/-! # Exact attention backpropagation with arbitrary real storage

The finite results are in MemoryFinite and MemoryAmplification. MemoryTradeoff
proves the limit and limsup formulae, and MemorySavings treats the two explicit
budget families. This file completes the conditional polynomial-saving test. -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open CircuitWork AsymptoticCosts DeltaRule Functional Filter
open scoped Topology
variable {a b x y : ℝ} {M : ℕ → ℕ}


def PolynomialSaving (f : ℕ → ℝ) (t : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, f n ≤ (n:ℝ)^(t-ε)

theorem saving_iff {f : ℕ → ℝ} (hu : Admissible f y) (hp : ∀ᶠ n in atTop, 1 ≤ f n) :
    PolynomialSaving f x ↔ logExponent f < x := by
  constructor
  · rintro ⟨ε,hε,h⟩
    exact ((admissible_of_power_le _ h).logExponent_le hp).trans_lt (sub_lt_self _ hε)
  intro h
  obtain ⟨c,hc,hc'⟩ := exists_between h
  exact ⟨x-c,sub_pos.mpr hc',by
    rw [sub_sub_cancel]
    exact eventually_power_le (hu.at_logExponent (hp.mono (fun _ he => zero_lt_one.trans_le he))) hc⟩

theorem deficit_saving (M : ℕ → ℕ) :
    PolynomialSaving (fun n => deficit n (M n)) 2 ↔ logExponent (effective M) < 1 := by
  rw [← saving_iff (effective_upper M) (Eventually.of_forall (effective_ge M))]
  constructor
  · rintro ⟨η,hη,h⟩
    let ε := min (η/2) 1
    have he : 0 < ε := lt_min (by positivity) zero_lt_one
    refine ⟨ε,he,?_⟩
    filter_upwards [h,eventually_ge_atTop 1] with n hn hn'
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
    apply le_of_sq_le_sq _ (by positivity)
    rw [effective_sq,← Real.rpow_mul_natCast (by positivity),Nat.cast_max,Nat.cast_one]
    push_cast
    refine max_le (Real.one_le_rpow h1 ?_) (hn.trans (Real.rpow_le_rpow_of_exponent_le h1 ?_))
    · linarith [show ε ≤ 1 from min_le_right _ _]
    · linarith [show ε ≤ η/2 from min_le_left _ _]
  rintro ⟨ε,he,h⟩
  refine ⟨2*ε,by positivity,?_⟩
  filter_upwards [h] with n hn
  have hh := pow_le_pow_left₀ (zero_le_one.trans (effective_ge M n)) hn 2
  rw [effective_sq,← Real.rpow_mul_natCast (by positivity),Nat.cast_max] at hh
  push_cast at hh
  rw [show (1-ε)*2 = 2-2*ε by ring] at hh
  exact (le_max_right _ _).trans hh

theorem wide_strict (H : SortedFormula) (ha : 1/2 < a) (hb : 0 ≤ b) (hu : b ≤ 1) :
    explicit a b < rankOmega 1 a 1 ↔ b < 1 := by
  have hp : 0 < a := by linarith
  have hw : rankOmega 1 a 1 = (2*a+1)^2/(4*a) := by
    rw [outer_value H hp zero_le_one,max_eq_left (by linarith)]
    field_simp
    <;> ring
  have h0 : 2 < (2*a+1)^2/(4*a) := (lt_div_iff₀ (by positivity)).mpr (by
    nlinarith [sq_pos_of_pos (show 0 < 2*a-1 by linarith)])
  rw [hw,wide_value ha hu,max_lt_iff,and_iff_right h0,div_lt_div_iff_of_pos_right (by positivity)]
  constructor
  · intro h
    exact hu.lt_of_ne (by rintro rfl; exact (lt_irrefl _ h))
  · intro h
    exact pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)

/-- Corollary 2.5. Both polynomial savings use eventual bounds with
fixed positive exponents and the original, possibly oscillating, budget. -/
theorem saving_exactly (H : SortedFormula)
    (ha : 1/2 < a) (hau : a ≤ 1) (M : ℕ → ℕ) :
    PolynomialSaving (cost a M) (rankOmega 1 a 1) ↔
    PolynomialSaving (fun n => deficit n (M n)) 2 := by
  have h0 : 0 < a := by linarith
  rw [saving_iff (all_costs_upper h0 hau M) ((cost_ge a M).mono fun _ h => h.1),
    deficit_saving,explicit_limsup H h0 hau,rate_eq]
  exact wide_strict H ha (effective_exp M).1 (effective_exp M).2

theorem explicit_limit (H : SortedFormula)
    (ha : 0 < a) (hau : a ≤ 1) (h : Tendsto (rate M) atTop (𝓝 b)) :
    PowerGrowth (cost a M) (explicit a b) := by
  have hb := le_of_lowerBound_of_admissible (effective_lower M) ((effective_growth M).mp h).upper
  rw [← explicit_tradeoff H ha hb]
  exact memory_growth ha hau h

end MatrixComplexity.MemoryRecomputationAttention
