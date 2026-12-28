import MatrixComplexityLean.SeedCoinLengthRate

/-! # A single test family with the required arithmetic and randomness exponents -/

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

def ready (K : ℝ) (e : ℕ → ℝ) (n : ℕ) := 0 < n ∧ 0 < err K e n ∧ err K e n < 1

def trial (K : ℝ) (e : ℕ → ℝ) (n : ℕ) : Setup :=
  if h : ready K e n then
    ⟨n,n,n,2^count K e n,1,err K e n,h.1,h.1,h.1,by positivity,h.2.1.le,h.2.2,le_rfl⟩
  else ⟨1,1,1,1,1,0,Nat.zero_lt_one,Nat.zero_lt_one,Nat.zero_lt_one,Nat.zero_lt_one,le_rfl,zero_lt_one,le_rfl⟩

theorem Schedule.ok (h : Schedule w e β) (hk : 0 < K) : ∀ᶠ n in atTop, ready K e n := by
  filter_upwards [h.den hk,h.valid,eventually_gt_atTop 0] with n hn he hp
  exact ⟨hp,hn.2.2.1,hn.2.2.2.trans_lt (he.2.1.trans_le he.2.2)⟩

theorem Schedule.need (h : Schedule w e β) (hk : 0 < K) :
    Grows (fun n => (trial K e n).need) K := by
  apply (size_rate K).mono ((size_rate K).scale (show (0:ℝ)<3 by norm_num))
  · filter_upwards [h.ok hk,h.den hk,h.valid] with n hn he hv
    simp only [trial,dif_pos hn,Setup.need,threshold,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_add,Nat.cast_one]
    exact (toll he.2.1 hv.1).2.2.trans (Nat.lt_floor_add_one _).le
  filter_upwards [h.ok hk,h.den hk] with n hn he
  simp only [trial,dif_pos hn,Setup.need,threshold,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_add,Nat.cast_one]
  have hp := width_cap (one_le_mul_of_one_le_of_one_le he.1 he.2.1)
  have hl : err K e n * 2^count K e n ≤ 2*(n:ℝ)^K := by
    change (factor K e n)⁻¹ * 2^width (factor K e n*(n:ℝ)^K) ≤ _
    rw [inv_mul_le_iff₀ (by linarith [he.1])]
    linarith
  have hu := Nat.floor_le (mul_nonneg hn.2.1.le (by positivity : 0 ≤ (2:ℝ)^count K e n))
  linarith [he.2.1]

theorem Schedule.shape (h : Schedule w e β) (hk : 0 < K) :
    Shape (trial K e) 1 1 1 K := by
  have ht := h.ok hk
  have he : ∀ᶠ n in atTop, (trial K e n).p = n ∧
      (trial K e n).d = n ∧ (trial K e n).q = n :=
    ht.mono fun n hn => by simp [trial,hn]
  have ha := h.tape_rate hk
  obtain ⟨D,hD,hg⟩ := h.gap
  refine ⟨?_,?_,?_,h.need hk,⟨K+β,?_⟩,⟨D,hD,?_⟩⟩
  · apply PowerGrowth.nat.mono PowerGrowth.nat <;>
      filter_upwards [he] with n hn <;> simp [hn.1]
  · apply PowerGrowth.nat.mono PowerGrowth.nat <;>
      filter_upwards [he] with n hn <;> simp [hn.2.1]
  · apply PowerGrowth.nat.mono PowerGrowth.nat <;>
      filter_upwards [he] with n hn <;> simp [hn.2.2]
  · apply ha.upper.reduce
    filter_upwards [ht] with n hn
    simp [trial,hn]
  filter_upwards [ht,hg,h.den hk] with n hn hu hv
  simp only [trial,dif_pos hn]
  linarith [hu.2.1,hu.2.2,hv.2.2.2]

theorem Schedule.supply (h : Schedule w e β) (hk : 0 < K) :
    ∃ a b : ℕ → ℕ, NatUpper a (cost K) ∧ NatUpper b (max 2 (cost K)) ∧
      ∀ᶠ n in atTop, Flat n n n (count K e n) (a n) (b n) (err K e n) := by
  have h₀ := Rates.upper (realRules false) (h.shape hk)
  rw [square_input le_rfl,square_formula hk.le] at h₀
  obtain ⟨a,b,ha,hb,ht⟩ := h₀
  refine ⟨a,b,ha,hb,?_⟩
  filter_upwards [ht,h.ok hk] with n hn he
  rw [trial,dif_pos he] at hn
  exact hn

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
