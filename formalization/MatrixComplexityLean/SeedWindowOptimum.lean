import MatrixComplexityLean.SeedWindowMethod
import MatrixComplexityLean.SeedFibreOptimum

/-! # All aspect ratios for real tests with isolated common complexifications -/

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


open Holomorphic Continuation

def extendedClass : ClassOfTests := fun z A => Isolated A z.need

theorem extended_plan (z : Setup) : ∃ A, extendedClass z A ∧
    Plan z A z.rankWork (z.total+z.rankWork) := by
  let L := splitAt (padded z.hp z.hq z.hk).1
  let M := splitAt (padded z.hq z.hp z.hk).1
  have hk : pieces z.p z.q z.need * pieces z.q z.p z.need ≤ threshold (size (Fin z.s)) z.ε := by
    simpa [size,Setup.need] using pieces_fit z.hp z.hq z.hk
  obtain ⟨N⟩ := has_nodes (Fin z.s)
  obtain ⟨A,hA,hg,hb,hw⟩ := combined L M N z.he hk (rectWork_spec z.rows z.d z.cols)
  refine ⟨A,?_,hg,hb,?_⟩
  · simpa only [size,Fintype.card_fin] using! hA
  simpa only [size,Fintype.card_fin] using! hw

theorem extended_upper (h : Shape e P D Q K) :
    Both extendedClass e (compression P D Q K) (max (input P D Q) (compression P D Q K)) :=
  ⟨_,_,h.gate_rate,h.total_rate.add (h.gate_rate.weaken (le_max_right _ _)),
    Eventually.of_forall fun n => extended_plan _⟩

theorem extended_lower (hardy : HardyCoordinates window) (ho : LocalOpen)
    (cut : Hyperplane) (inter : Intersection)
    (h : Shape e P D Q K) (hx : InClass extendedClass e .gates b X) :
    compression P D Q K ≤ X := by
  have ht := target_rate h.p h.q h.k
  have hg := phi_rate h.hp h.hd h.hq (show 0 ≤ area P Q K from le_max_left _ _)
    h.p h.d h.q ht (growing_one h.p) (growing_one h.d) (growing_one h.q) (growing_one ht)
  obtain ⟨δ,hδ,he⟩ := h.gap
  obtain ⟨f,hf,hh⟩ := hx
  have hc : (0:ℝ) < 2 := by norm_num
  refine le_of_lowerBound_of_admissible (hg.scale hδ).lower ((hf.scale hc).reduce ?_)
  filter_upwards [he,hg.pos,hh] with n hn hp hv
  obtain ⟨A,ht,hA,hb⟩ := hv
  let z := e n
  have hs : Isolated A (threshold (size (Fin z.s)) z.ε) := by
    simpa only [size,Fintype.card_fin] using! ht
  obtain ⟨u,hu⟩ := (strong_tail hardy ho cut inter z.hp z.hd z.hq z.he hA hs).exists
  have H : z.c-z.ε ≤ (uniform (Fin z.s)).mass
      (event A u (ComplexCost z.p z.d z.q z.need)) := by
    simpa only [size,Fintype.card_fin] using! hu
  have hl := expected_lower _ (div_pos hp hc).le
    (fun m hm => (div_le_iff₀ hc).mpr (by rw [mul_comm]; exact hm)) H
  have hy := hl.trans (hb.mean (graphPoint u))
  rw [← mul_div_assoc] at hy
  apply (mul_le_mul_of_nonneg_right hn hp.le).trans
  rw [mul_comm (2:ℝ)]
  exact (div_le_iff₀ hc).mp hy

theorem rectangular_extended (hardy : HardyCoordinates window) (ho : LocalOpen)
    (cut : Hyperplane) (inter : Intersection) (h : Shape e P D Q K) :
    ClassRates extendedClass e (compression P D Q K) (max (input P D Q) (compression P D Q K)) :=
  class_rates h (extended_upper h) (fun _ _ => extended_lower hardy ho cut inter h)

end Rates

end Machines

end MatrixComplexity.LimitedRandomness
