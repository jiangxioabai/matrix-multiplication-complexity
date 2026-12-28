import MatrixComplexityLean.SeedRealize

/-! # Equating the weighted real estimate with boundedness in the germ field -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Arcs
open Asymptotics
variable [Fintype I] [Fintype J]

open Lens
variable {K : Type} [Field K] {L : Lens ℝ K} {x τ : K}

theorem limited_iff :
    L.Limited x ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in puncture, |L.read t x| ≤ C := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨|a|+1,by positivity,
      ((Tendsto.abs ha).eventually (eventually_lt_nhds (lt_add_one |a|))).mono
        fun _ h => le_of_lt h⟩
  rintro ⟨C,hc,h⟩
  rcases L.limit x with he|hi
  · exact he
  by_cases hx : x=0
  · rw [hx]; exact L.small_zero.limited
  have hv : Tendsto (fun t => C * |L.read t x⁻¹|) puncture (𝓝 0) := by
    simpa using hi.abs.const_mul C
  obtain ⟨t,ht,hu,hm,h1⟩ := (h.and ((hv.eventually (eventually_lt_nhds zero_lt_one)).and
    ((L.mul x x⁻¹).and (L.const 1)))).exists
  have hl := (mul_le_mul_of_nonneg_right ht (abs_nonneg (L.read t x⁻¹))).trans_lt hu
  rw [← abs_mul,← hm,mul_inv_cancel₀ hx,← map_one L.lift,h1,abs_one] at hl
  exact (lt_irrefl _ hl).elim

theorem scale_rule (k : ℕ) {f : ℝ → ℝ} (ht : ∀ᶠ t in puncture, L.read t τ=t)
    (he : ∀ᶠ t in puncture, L.read t x=f t) :
    L.Limited ((τ^k)⁻¹*x) ↔ BoundedBy k f := by
  rw [limited_iff]
  unfold BoundedBy
  apply exists_congr
  intro C
  apply and_congr_right
  intro _
  apply eventually_congr
  filter_upwards [L.mul (τ^k)⁻¹ x,L.inv (τ^k),read_pow L τ k,ht,he,eventually_between]
    with t hm hi hp hu hv hx
  rw [hm,hi,hp,hu,hv,← div_eq_inv_mul,abs_div,abs_of_pos (pow_pos hx.1 _),
    div_le_iff₀ (pow_pos hx.1 _)]

end Arcs

end MatrixComplexity.LimitedRandomness
