import MatrixComplexityLean.SeedOneStage
import MatrixComplexityLean.SeedInputCost
import MatrixComplexityLean.SeedTailBound

/-! # From finite tails and access bounds to optimal exponents -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Rates
open Deck Construction Real DeltaRule.RectangularRankPowerProgram
variable {F : Type} [RCLike F] {R : Rules F} {e : ℕ → Setup}
    {P D Q H X Y Z K G B : ℝ}
    {u : Use} {b : Risk}

theorem by_price (h : Shape e P D Q K) (hx : Achievable R e u b X)
    {g : ℕ → ℝ} (hg : PowerGrowth g B) {C : ℝ} (hc : 0 < C)
    (cost : ∀ n t, 0 < g n → Attains R (e n) u .mean t →
      ((e n).c-(e n).ε)*g n ≤ C*t) : B ≤ X := by
  obtain ⟨δ,hδ,he⟩ := h.gap
  obtain ⟨f,hf,hh⟩ := hx
  refine le_of_lowerBound_of_admissible (hg.scale hδ).lower ((hf.scale hc).reduce ?_)
  filter_upwards [he,hg.pos,hh] with n hn hp ht
  obtain ⟨A,hA,hb⟩ := ht
  exact (mul_le_mul_of_nonneg_right hn hp.le).trans (cost n (f n) hp ⟨A,hA,hb.mean⟩)

theorem access_rate (hs : Smooth R.ops) (hr : R.free = false) (h : Shape e P D Q K)
    (hx : Achievable R e .work b X) : input P D Q ≤ X := by
  apply by_price h hx (((h.p.mul h.d).max (h.d.mul h.q)).max (h.p.mul h.q))
    (show (0:ℝ) < 2 by norm_num)
  rintro n t _ ⟨A,hA,hb⟩
  obtain ⟨v,hv⟩ := (hA.ae_input hs hr (e n).hp (e n).hq).exists
  refine le_trans ?_ (hv.trans (mul_le_mul_of_nonneg_left (hb (graphPoint v)) (by norm_num)))
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (e n).hc.le)
  simp only [Deck.entries,Nat.cast_add,Nat.cast_mul]
  refine max_le (max_le ?_ ?_) ?_ <;> norm_cast <;> omega

def Tail (R : Rules F) (e : Setup) (E : ℕ → Prop) :=
  ∀ A : Trials e F, Valid R A (uniform _) e.c e.ε →
    ∀ᵐ v : XY e.p e.d e.q → F, e.c-e.ε ≤ (uniform _).mass (event A v E)

theorem tail_rate (h : Shape e P D Q K) (hx : Achievable R e .gates b X)
    {E : ℕ → ℕ → Prop} (he : ∀ n, Tail R (e n) (E n))
    {g : ℕ → ℝ} (hg : PowerGrowth g B) {C : ℝ} (hc : 0 < C)
    (cost : ∀ n m, E n m → g n ≤ C*m) : B ≤ X := by
  apply by_price h hx hg hc
  rintro n t hp ⟨A,hA,hb⟩
  obtain ⟨v,hv⟩ := (he n A hA).exists
  have hh := expected_lower _ (div_pos hp hc).le
    (fun m hm => (div_le_iff₀ hc).mpr (by rw [mul_comm]; exact cost n m hm)) hv
  have hl := hh.trans (hb (graphPoint v))
  rw [← mul_div_assoc] at hl
  rw [mul_comm C]
  exact (div_le_iff₀ hc).mp hl

end Rates

end Machines

end MatrixComplexity.LimitedRandomness
