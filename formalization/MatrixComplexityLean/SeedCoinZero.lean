import MatrixComplexityLean.SeedCoinTradeoff

/-! # The two deterministic endpoints for adaptive fair tapes -/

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

theorem zero_price (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    [Countable A] {P : Tape A n n n} (hn : 0 < n) (hc : 0 < c)
    (hv : P.Valid c 0) (hm : P.Mean P.gates B) :
    c/2*(n:ℝ)^rankOmega 1 1 1 ≤ 144*B := by
  by_contra! h
  obtain ⟨u,hu⟩ := P.generic.exists
  rw [← cost_zero] at h
  obtain ⟨s,hs,hp,hg⟩ := hv.cheap u hm (by positivity) (half_pos hc) h.le
  have hl := hv.many hardy top hn le_rfl le_rfl (by norm_num) hu hs hg
    (r:=1) (by simp)
  have h₁ : s.Nonempty := Finset.card_pos.mp (by
    by_contra! he
    have hs' : s = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hs',mass] at hp
    linarith)
  obtain ⟨i,hi⟩ := h₁
  have hh := hl _ (Finset.singleton_subset_iff.mpr hi) (by simp)
  simp [mass] at hh
  exact (prob_pos _).not_ge hh

theorem zero_lower (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (hc : 0 < c) (hg : Admissible g G) (hv : ∀ᶠ n : ℕ in atTop,
      ∃ (A : Type) (_ : Countable A) (P : Tape A n n n),
        P.Valid c 0 ∧ P.Mean P.gates (g n)) : rankOmega 1 1 1 ≤ G := by
  apply le_of_lowerBound_of_admissible ((size_rate _).scale (half_pos hc)).lower
  apply (hg.scale (show (0:ℝ)<144 by norm_num)).reduce
  filter_upwards [hv,eventually_gt_atTop (0:ℕ)] with n h hn
  obtain ⟨A,inst,P,hP,hm⟩ := h
  exact zero_price hardy top hn hc hP hm

def deterministic (n : ℕ) : Setup :=
  ⟨max n 1,max n 1,max n 1,1,1,0,by omega,by omega,by omega,by omega,le_rfl,zero_lt_one,le_rfl⟩

theorem no_bits :
    ∃ a b : ℕ → ℕ, NatUpper a (rankOmega 1 1 1) ∧ NatUpper b (rankOmega 1 1 1) ∧
      ∀ᶠ n in atTop, ∃ P : Plan n n n, P.Valid 1 0 ∧ P.Limit (a n) (b n) ∧ P.length ≤ 0 := by
  have hn : Grows (fun n => max n 1) 1 := by
    apply PowerGrowth.nat.mono PowerGrowth.nat <;>
      filter_upwards [eventually_ge_atTop (1:ℕ)] with n hh <;> simp [max_eq_left hh]
  have hs : Shape deterministic 1 1 1 0 := by
    refine ⟨hn,hn,hn,?_,⟨0,NatUpper.const 1⟩,
      ⟨1,zero_lt_one,Eventually.of_forall fun _ => by simp [deterministic]⟩⟩
    simpa [Grows,Setup.need,threshold,deterministic] using PowerGrowth.const (c:=1) zero_lt_one
  have h := Rates.upper (realRules false) hs
  have ht : 2 ≤ rankOmega 1 1 1 := by linarith [(omega_pairs zero_le_one zero_le_one zero_le_one).1]
  rw [square_formula le_rfl,square_input le_rfl,show alpha 0 = 1 by simp [alpha],max_eq_right ht] at h
  obtain ⟨a,b,ha,hb,he⟩ := h
  refine ⟨a,b,ha,hb,?_⟩
  filter_upwards [he,eventually_ge_atTop (1:ℕ)] with n hv hn'
  simp only [deterministic,max_eq_left hn'] at hv
  have hf : Flat n n n 0 (a n) (b n) 0 := hv
  exact hf.uniformPlan le_rfl le_rfl

end Coin

end Machines

end MatrixComplexity.LimitedRandomness
