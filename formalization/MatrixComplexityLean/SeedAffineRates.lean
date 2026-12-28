import MatrixComplexityLean.SeedAffineFamily

/-! # The exact cost in the locally affine and transverse-slice classes -/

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


theorem slice_lower (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (h : Shape e P D Q K) (hx : InClass sliceClass e .gates b X) :
    compression P D Q K ≤ X := by
  have ht := target_rate h.p h.q h.k
  have hg := phi_rate h.hp h.hd h.hq (show 0 ≤ area P Q K from le_max_left _ _)
    h.p h.d h.q ht (growing_one h.p) (growing_one h.d) (growing_one h.q) (growing_one ht)
  obtain ⟨δ,hδ,he⟩ := h.gap
  obtain ⟨f,hf,hh⟩ := hx
  have hc : (0:ℝ) < 4 := by norm_num
  refine le_of_lowerBound_of_admissible (hg.scale hδ).lower ((hf.scale hc).reduce ?_)
  filter_upwards [he,hg.pos,hh] with n hn hp hv
  obtain ⟨A,ht,hA,hb⟩ := hv
  let z := e n
  have hs : Sliced Model A (threshold (size (Fin z.s)) z.ε) := by
    simpa only [size,Fintype.card_fin] using! ht
  obtain ⟨u,hu⟩ := (hA.slice_tail hardy top rfl z.hp z.hd z.hq z.he hs).exists
  have H : z.c-z.ε ≤ (uniform (Fin z.s)).mass
      (event A u (SliceCost z.p z.d z.q z.need)) := by
    simpa only [size,Fintype.card_fin] using! hu
  have hl := expected_lower _ (div_pos hp hc).le
    (fun m hm => (div_le_iff₀ hc).mpr (by rw [mul_comm]; exact hm)) H
  have hy := hl.trans (hb.mean (graphPoint u))
  rw [← mul_div_assoc] at hy
  apply (mul_le_mul_of_nonneg_right hn hp.le).trans
  rw [mul_comm (4:ℝ)]
  exact (div_le_iff₀ hc).mp hy

structure Restricted (e : ℕ → Setup) (G B : ℝ) : Prop where
  upper : Both linearClass e G B
  gates : ∀ b X, (InClass linearClass e .gates b X ↔ G ≤ X) ∧
    (InClass sliceClass e .gates b X ↔ G ≤ X)
  work : ∀ b X, (InClass linearClass e .work b X ↔ B ≤ X) ∧
    (InClass sliceClass e .work b X ↔ B ≤ X)

theorem rectangular_affine (hardy : HardyCoordinates realOps) (top : Link.NoRetraction)
    (h : Shape e P D Q K) :
    Restricted e (compression P D Q K) (max (input P D Q) (compression P D Q K)) := by
  have hu := affine_upper h
  refine ⟨hu,?_,?_⟩
  · intro b X
    have hl := slice_lower (X:=X) (b:=b) hardy top h
    have hr := fun hx => (hu.attains b (X:=X) hx le_rfl).1
    exact ⟨⟨fun h => hl h.sliced,hr⟩,⟨hl,fun h => (hr h).sliced⟩⟩
  intro b X
  have hl := fun hx : InClass sliceClass e .work b X =>
    max_le (access_rate real_smooth rfl h hx.unrestricted)
      (slice_lower hardy top h hx.gates)
  have hr := fun hx => (hu.attains b le_rfl (Y:=X) hx).2
  exact ⟨⟨fun h => hl h.sliced,hr⟩,⟨hl,fun h => (hr h).sliced⟩⟩

end Rates

end Machines

end MatrixComplexity.LimitedRandomness
