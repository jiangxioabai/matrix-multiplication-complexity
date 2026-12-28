import MatrixComplexityLean.SeedPlanRate

/-! # Simultaneous optimal-shape upper bounds for arbitrary rectangular dimensions -/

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

theorem upper (R : Rules F) (h : Shape e P D Q K) :
    Joint R e (compression P D Q K) (max (input P D Q) (compression P D Q K)) := by
  obtain ⟨B,hb⟩ := h.poly
  have ha : NatUpper (fun n => (e n).prepare) (input P D Q) :=
    encode_rate (d:=fun n => (e n).d) (padded_upper h.p h.q h.k) h.d.upper
      (padded_upper h.q h.p h.k) (bits_rate hb)
  have hr : NatUpper (fun n => (e n).rows) (LimitedRandomness.cut P Q (area P Q K)) :=
    (length_rate h.p h.q h.k).upper
  have hc : NatUpper (fun n => (e n).cols) (LimitedRandomness.cut Q P (area P Q K)) :=
    h.rev.upper
  have hl := hr.mul hc
  rw [cut_sum h.fits] at hl
  have ht : area P Q K ≤ input P D Q := h.fits.trans (le_max_right _ _)
  refine ⟨_,fun n => (e n).total,h.gate_rate,?_,Eventually.of_forall fun n => prepare_one _ _⟩
  exact ((ha.weaken (le_max_left _ _)).add (h.gate_rate.weaken (le_max_right _ _))).add
    (hl.weaken (ht.trans (le_max_left _ _)))


theorem gates_le {out : (I → F) → Bill} {U : Set (I → F)} {Bk : Bank F I} (h : Tree R out U Bk m n) (hm : m ≤ n) (x) (hx : x ∈ U) :
    (out x).gates ≤ (out x).work := by
  induction h with
  | leaf b h => rw [h _ hx]; exact hm
  | step h _ ih => exact ih (by cases h <;> omega) hx
  | @compare U P m n f g _ _ _ _ _ hl he hr =>
    rcases either R (f x - g x) with hy|hy|hy
    · exact hl (by omega) ⟨hx,hy⟩
    · exact he (by omega) ⟨hx,hy⟩
    exact hr (by omega) ⟨hx,hy⟩

theorem Achievable.gates (h : Achievable R e .work b X) :
    Achievable R e .gates b X := by
  obtain ⟨f,hf,h⟩ := h
  refine ⟨_,hf,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨A,ha,hb⟩ := hn
  refine ⟨A,ha,fun x => ?_⟩
  have hg (i) : Use.read .gates (A i x) ≤ Use.read .work (A i x) :=
    Nat.cast_le.mpr (gates_le (ha.computes i) le_rfl x (mem_univ _))
  cases b with
  | worst => exact fun i => (hg i).trans (hb x i)
  | mean => exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i)
      ((uniform _).pos i)).trans (hb x)

end Rates

end Machines

end MatrixComplexity.LimitedRandomness
