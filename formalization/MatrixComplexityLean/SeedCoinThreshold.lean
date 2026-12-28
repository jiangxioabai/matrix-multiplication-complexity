import MatrixComplexityLean.SeedCoinInverse
import MatrixComplexityLean.SeedCoinPaths

/-! # Quantitative cost of any short list of accepting leaves on a square input -/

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

open Geometry
theorem price_floor (hn : 0 < n) (hk : 0 < k) (hγ : 0 ≤ γ) (hγ' : γ ≤ 2)
    (hs : (k:ℝ) ≤ (n:ℝ)^γ) : (n:ℝ)^cost γ ≤ phi n n n (capped n n n k) := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 0 ≤ 1+(1:ℝ)-γ := by linarith
  have ht : (1:ℝ) ≤ target n n k := by exact_mod_cast target_pos hn hn hk
  have hv := phi_pow zero_le_one zero_le_one zero_le_one h₂ h₁
  have hh := square_formula (D:=1) hγ
  rw [compression,Rates.area,max_eq_right h₂] at hh
  rw [Real.rpow_one,hh] at hv
  unfold cost
  rw [← hv,capped,reduced_eq h₁ h₁ h₁ ht (Or.inr (min_le_left _ _))]
  apply phi_mono h₁ h₁ h₁ (Real.one_le_rpow h₁ h₂)
  apply le_trans _ (Nat.le_ceil _)
  rw [Real.rpow_sub (by positivity),Real.rpow_add (by positivity),Real.rpow_one]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hs

namespace Tape
variable {P : Tape A n n n} {u₀ : XY n n n → ℝ}

theorem Valid.many (h : P.Valid c ε) (hardy : HardyCoordinates realOps)
    (top : Link.NoRetraction) (hn : 0 < n) (he : 0 ≤ ε) (hγ : 0 ≤ γ) (hγ' : γ ≤ 2)
    (hu : P.Stable u₀) (hv : P.live (graphPoint u₀) s)
    (hg : ∀ i ∈ s, 72*(P.gates i:ℝ) < (n:ℝ)^cost γ)
    (hr : (r:ℝ) ≤ (n:ℝ)^γ) : Light s P.depth r ε := by
  intro t ht hh
  have hl : P.live (graphPoint u₀) t := fun i hi => hv i (ht hi)
  by_contra! hm
  have h₁ : 0 < t.card := Finset.card_pos.mpr (by
    by_contra! h₀
    simp [h₀,mass] at hm
    linarith)
  obtain ⟨_,H,hH⟩ := h.family hu hl hm
  have h₂ : size t = t.card := by simp [size]
  obtain ⟨i,hg'⟩ := max_cost hardy top hn hn hn (h₂.symm ▸ h₁) hH.real
  have h₃ : (size t:ℝ) ≤ (n:ℝ)^γ :=
    (Nat.cast_le.mpr (h₂.le.trans hh)).trans hr
  exact (hg i (ht i.2)).not_ge ((price_floor hn (h₂.symm ▸ h₁) hγ hγ' h₃).trans hg'.measured)

end Tape

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
