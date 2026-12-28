import MatrixComplexityLean.SeedCoinThresholdBits
import MatrixComplexityLean.SeedCoinLogRate

/-! # The adaptive converse, including polynomially small error and variable gap -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Coin
open Deck Construction Rates Real
open DeltaRule.RectangularRankPowerProgram
variable {a b c t u x y z η B D E G H J K M S T U V W X Y Z : ℝ}
    {s t₀ : Finset A} {f : A → ℕ}
variable {e w g : ℕ → ℝ} {j₀ : ℕ → ℕ}
structure Schedule (w e : ℕ → ℝ) (β : ℝ) : Prop where
  exponent : 0 ≤ β
  decay : PowerGrowth e (-β)
  gap : ∃ D, 0 < D ∧ ∀ᶠ n in atTop, 0 < e n ∧ w n ≤ 1 ∧ D ≤ w n-e n

theorem Schedule.valid (h : Schedule w e β) :
    ∀ᶠ n in atTop, 0 < e n ∧ e n < w n ∧ w n ≤ 1 := by
  obtain ⟨D,hD,hg⟩ := h.gap
  filter_upwards [hg] with n hn using ⟨hn.1,by linarith [hn.2.2],hn.2.1⟩

def Necessary (w e : ℕ → ℝ) (K β G : ℝ) :=
  ∀ g : ℕ → ℝ, Admissible g G → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ {A : Type} [Countable A] (P : Tape A n n n),
      P.Valid (w n) (e n) → P.Mean P.gates (g n) →
        (∀ B, P.Mean P.depth B → ((w n-e n)*(K+β)-δ)*lg n ≤ B) ∧
        (∀ B, P.Limit P.depth B → (K+β-δ)*lg n ≤ B)

theorem small_losses (hk : 0 < K) (hb : 0 ≤ β) (hd : 0 < D) (hδ : 0 < δ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ < K ∧ ξ < D ∧ ξ*(K+β+2) ≤ δ := by
  have hh : 0 < K+β+2 := by positivity
  obtain ⟨ξ,hl,hu⟩ := exists_between
    (lt_min hk (lt_min hd (div_pos hδ hh)))
  exact ⟨ξ,hl,(lt_min_iff.mp hu).1,(lt_min_iff.mp (lt_min_iff.mp hu).2).1,
    ((lt_div_iff₀ hh).mp (lt_min_iff.mp (lt_min_iff.mp hu).2).2).le⟩

theorem floor_rate (hg : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, 1 < ⌊(n:ℝ)^γ⌋₊ ∧
      ((⌊(n:ℝ)^γ⌋₊:ℝ) ≤ (n:ℝ)^γ) ∧ 0 < lg n := by
  have h := (size_rate γ).tendsto hg
  filter_upwards [h.eventually (eventually_ge_atTop 2),
    lg_large.eventually (eventually_gt_atTop 0)] with n hn hl
  have hh : (2:ℝ) ≤ (n:ℝ)^γ := hn
  exact ⟨Nat.le_floor (by push_cast; linarith),Nat.floor_le (by linarith),hl⟩

theorem converse (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hs : Schedule w e β) (hk : 0 < K) (hu : K ≤ 2) :
    Necessary w e K β (cost K) := by
  intro g hg δ hδ
  obtain ⟨D,hD,hg'⟩ := hs.gap
  obtain ⟨ξ,hξ,h₁,h₂,h₃⟩ := small_losses hk hs.exponent hD hδ
  let γ := K-ξ
  have hp : 0 < γ := sub_pos.mpr h₁
  have hq : γ < K := sub_lt_self K hξ
  have hc := smaller_cost hp.le hu hq
  have hl := ((size_rate γ).floor
    (((size_rate γ).tendsto hp).eventually (eventually_ge_atTop 1))).div hs.decay
  filter_upwards [hg',dominates hg hc hξ,lg_lower hl hξ,floor_rate hp,
    eventually_gt_atTop (0:ℕ)] with n hn hm hh hf hn'
  intro A inst P hv hP
  have hb := hn.1
  have hw := hn.2.1
  have hd := hn.2.2
  have h₄ : e n+ξ < w n := by linarith
  obtain ⟨hm',ht⟩ := hv.floor hardy top hn' hb h₄ hw hξ hp.le
    (hq.le.trans hu) hf.2.1 hf.1 hP hm
  have h₅ : (K+β-2*ξ)*lg n ≤ lg (⌊(n:ℝ)^γ⌋₊/e n) := by
    rw [show K+β-2*ξ = γ - -β - ξ by unfold γ; ring]
    exact hh
  constructor
  · intro B hB
    apply le_trans _ (hm' _ hB)
    apply le_trans _ (mul_le_mul_of_nonneg_left h₅ (show 0 ≤ w n-e n-ξ by linarith))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hf.2.2.le
    nlinarith [sq_nonneg ξ]
  intro B hB
  apply le_trans _ (h₅.trans (ht _ hB))
  apply mul_le_mul_of_nonneg_right _ hf.2.2.le
  nlinarith [mul_nonneg hξ.le (add_nonneg hk.le hs.exponent)]

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
