import MatrixComplexityLean.SeedPriceBounds

/-! # Matching exponents for real and complex trees, Corollary 7.2 -/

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

theorem match_of_joint (hs : Smooth R.ops) (hr : R.free = false) (h : Shape e P D Q K)
    (hj : Joint R e G (max (input P D Q) G))
    (hl : ∀ b X, Achievable R e .gates b X → G ≤ X) :
    Exact R e G (max (input P D Q) G) := by
  refine ⟨hj,?_,?_⟩
  · exact fun b X => ⟨hl b X,fun hX => (hj.achieves b).1.weaken hX⟩
  exact fun b X => ⟨fun ha => max_le (access_rate hs hr h ha) (hl b X ha.gates),
    fun hX => (hj.achieves b).2.weaken hX⟩

theorem uncapped (h : Shape e P D Q K)
    (hw : min P Q ≤ D ∨ area P Q K ≤ 2*D ∨ K = 0)
    (hx : Achievable R e .gates b X)
    (he : ∀ n, Tail R (e n) (e n).event) : compression P D Q K ≤ X := by
  rcases hw with h₁|h₂|h₃
  · have hc := capped_lower h hx he
    dsimp only at hc
    rw [min_eq_left (le_max_of_le_right (by linarith))] at hc
    exact hc
  · have hc := capped_lower h hx he
    dsimp only at hc
    rw [min_eq_left (le_max_of_le_left (by linarith))] at hc
    exact hc
  have hl := enum_lower h hx he
  rw [h₃,sub_zero] at hl
  rw [compression,h₃,area,sub_zero,max_eq_right (add_nonneg h.hp h.hq),optimum,cut_full,
    add_comm P,cut_full]
  exact hl

theorem rectangular_real (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (h : Shape e P D Q K)
    (hw : min P Q ≤ D ∨ area P Q K ≤ 2*D ∨ K = 0) :
    Exact (realRules false) e (compression P D Q K) (max (input P D Q) (compression P D Q K)) :=
  match_of_joint real_smooth rfl h (upper _ h)
    fun _ _ hx => uncapped h hw hx (fun _ => real_event hardy top rfl _)

open Holomorphic in
theorem rectangular_complex (hardy : HardyCoordinates complexOps) (ho : LocalOpen)
    (cut : Hyperplane) (inter : Intersection)
    (h : Shape e P D Q K) :
    Exact complexRules e (compression P D Q K) (max (input P D Q) (compression P D Q K)) := by
  apply match_of_joint complex_smooth rfl h (upper _ h)
  intro b X hx
  apply full_price h hx (E:=fun n => ComplexCost (e n).p (e n).d (e n).q (e n).need)
    _ (show (0:ℝ) < 2 by norm_num) (fun _ _ hm => hm)
  intro n A hv
  simpa only [size,Fintype.card_fin] using!
    complex_tail hardy ho cut inter (e n).hp (e n).hd (e n).hq (e n).he hv

end Rates

end Machines

end MatrixComplexity.LimitedRandomness
