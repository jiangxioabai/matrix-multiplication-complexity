import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Cost exponents and overhead

The transfer lemmas convert finite reductions with constant multiplicative
overhead and an additive power cost into comparisons of asymptotic exponents.
-/

namespace MatrixComplexity.AsymptoticCosts

open Filter
open scoped Topology

/-- The eventual cost is bounded by a constant times `N^(τ+ε)` for every
positive exponent slack `ε`. -/
def Admissible (cost : ℕ → ℝ) (τ : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ᶠ n : ℕ in atTop, cost n ≤ C * (n : ℝ) ^ (τ + ε)

/-- A lower exponent with positive exponent slack. -/
def LowerBound (cost : ℕ → ℝ) (γ : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (γ - ε) ≤ cost n

/-- An eventual upper exponent is equivalent to a bound at every positive
size. A single larger constant covers the finite initial segment. -/
theorem admissible_iff_all_positive_sizes {cost : ℕ → ℝ} {τ : ℝ} :
    Admissible cost τ ↔
      ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
        cost n ≤ C * (n : ℝ) ^ (τ + ε) := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hbound⟩ := h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 hbound
    let initial : ℝ := ∑ i ∈ Finset.range N, |cost i / (i : ℝ) ^ (τ + ε)|
    have hinit : 0 ≤ initial := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    refine ⟨C + initial, add_pos_of_pos_of_nonneg hC hinit, ?_⟩
    intro n hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
    have hp := Real.rpow_pos_of_pos hnpos (τ + ε)
    by_cases hlarge : N ≤ n
    · exact (hN n hlarge).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hinit) hp.le)
    · have hterm : |cost n / (n : ℝ) ^ (τ + ε)| ≤ initial :=
        Finset.single_le_sum (f := fun i : ℕ => |cost i / (i : ℝ) ^ (τ + ε)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (lt_of_not_ge hlarge))
      exact (div_le_iff₀ hp).mp
        ((le_abs_self _).trans (hterm.trans (le_add_of_nonneg_left hC.le)))
  · intro h ε hε
    obtain ⟨C, hC, hbound⟩ := h ε hε
    exact ⟨C, hC, (eventually_ge_atTop (1 : ℕ)).mono hbound⟩

noncomputable def exponent (cost : ℕ → ℝ) : ℝ :=
  sInf {τ | Admissible cost τ}

private theorem eventually_cast_one_le : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact_mod_cast hn

/-- A finite reduction with additive overhead `D·N^β` preserves the larger
of the exponent of the subroutine and the overhead exponent. -/
theorem admissible_of_overhead {f g : ℕ → ℝ} {τ β A D : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hg : Admissible g τ)
    (hfg : ∀ᶠ n : ℕ in atTop, f n ≤ A * g n + D * (n : ℝ) ^ β) :
    Admissible f (max τ β) := by
  intro ε hε
  obtain ⟨C, hC, hcost⟩ := hg ε hε
  refine ⟨A * C + D + 1, by positivity, ?_⟩
  filter_upwards [hfg, hcost, eventually_cast_one_le] with n hreduce hn hn1
  have hτ : τ + ε ≤ max τ β + ε := by linarith [le_max_left τ β]
  have hβ : β ≤ max τ β + ε := (le_max_right _ _).trans (le_add_of_nonneg_right hε.le)
  let z : ℝ := (n : ℝ) ^ (max τ β + ε)
  have hz : 0 ≤ z := Real.rpow_nonneg (le_trans zero_le_one hn1) _
  have hterm : g n ≤ C * z :=
    hn.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hτ) hC.le)
  have hover : (n : ℝ) ^ β ≤ z := Real.rpow_le_rpow_of_exponent_le hn1 hβ
  calc
    f n ≤ A * g n + D * (n : ℝ) ^ β := hreduce
    _ ≤ A * (C * z) + D * z := add_le_add
      (mul_le_mul_of_nonneg_left hterm hA) (mul_le_mul_of_nonneg_left hover hD)
    _ = (A * C + D) * z := by rw [add_mul, mul_assoc]
    _ ≤ (A * C + D + 1) * z :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hz

/-- An admissible upper exponent cannot be smaller than a lower exponent. -/
theorem le_of_lowerBound_of_admissible {f : ℕ → ℝ} {γ τ : ℝ}
    (hlower : LowerBound f γ) (hupper : Admissible f τ) : γ ≤ τ := by
  by_contra! hbad
  let ε := (γ - τ) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hgap : 0 < (γ - ε) - (τ + ε) := by dsimp [ε]; linarith
  obtain ⟨C, _, hcost⟩ := hupper ε hε
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ ((γ - ε) - (τ + ε))) atTop atTop :=
    (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
  have hfalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [tendsto_atTop.1 htend (C + 1), hlower ε hε, hcost,
      eventually_cast_one_le] with n hlarge hmin hmax hn
    have hpos : 0 < (n : ℝ) := zero_lt_one.trans_le hn
    rw [Real.rpow_sub hpos] at hlarge
    have hsmall : (n : ℝ) ^ (γ - ε) / (n : ℝ) ^ (τ + ε) ≤ C :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hpos _)).2 (hmin.trans hmax)
    linarith
  exact hfalse.exists.choose_spec

/-- When the forward reduction has overhead exponent at most `γ` and the
reverse reduction has overhead exponent strictly below `γ`, a source with
matching upper and lower exponent `γ` transfers that exponent to the target. -/
theorem exponent_eq_of_overhead_reductions {f g : ℕ → ℝ} {γ β₁ β₂ A₁ A₂ D₁ D₂ : ℝ}
    (hupper : Admissible g γ) (hlower : LowerBound g γ)
    (hβ₁ : β₁ ≤ γ) (hβ₂ : β₂ < γ)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hforward : ∀ᶠ n : ℕ in atTop, f n ≤ A₁ * g n + D₁ * (n : ℝ) ^ β₁)
    (hreverse : ∀ᶠ n : ℕ in atTop, g n ≤ A₂ * f n + D₂ * (n : ℝ) ^ β₂) :
    exponent f = γ := by
  have hγ : Admissible f γ := by
    simpa only [max_eq_left hβ₁] using admissible_of_overhead hA₁ hD₁ hupper hforward
  have hleast : ∀ τ, Admissible f τ → γ ≤ τ := by
    intro τ hτ
    have h := le_of_lowerBound_of_admissible hlower
      (admissible_of_overhead hA₂ hD₂ hτ hreverse)
    exact (le_max_iff.mp h).resolve_right (not_le.mpr hβ₂)
  have hmem : γ ∈ {τ | Admissible f τ} := hγ
  have hbelow : BddBelow {τ | Admissible f τ} := ⟨γ, fun _ h => hleast _ h⟩
  exact le_antisymm (csInf_le hbelow hmem) (le_csInf ⟨γ, hmem⟩ (fun _ h => hleast _ h))

end MatrixComplexity.AsymptoticCosts
