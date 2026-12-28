import MatrixComplexityLean.SeedOpen

/-! # Small definable solutions near a finite holomorphic fibre -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Holomorphic

def distanceSq (x : I → ℂ) := ∑ i, ‖x i‖^2

theorem dist_nonneg (x : I → ℂ) : 0 ≤ distanceSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

variable {o : Alphabet ℂ}

theorem dist_expr : Expr o (fun r : Sample ℂ I => (distanceSq r.2 : ℂ)) := by
  simp only [distanceSq,Complex.ofReal_sum]
  exact Expr.sum Finset.univ fun i => (Expr.var i).normSq

theorem pick {L : Lens ℂ K} (choice : Skolem o L)
    {f : (I → ℂ) → I → ℂ} (h : LocallyOnto f)
    (he : ExprVec o (fun r : Sample ℂ I => f r.2)) (w : I → ℂ) :
    ∃ z : I → K, Tiny L z ∧ ∀ᶠ r in puncture, f (down L r z) = (r:ℂ) • w := by
  let P := fun r : Sample ℂ I => f r.2 = (r.1:ℂ) • w
  have hp : Test o P :=
    Test.vec he (b:=fun r => (r.1:ℂ) • w) (fun i => Expr.time.mul (Expr.const _))
  have ha : ∀ᶠ r in puncture, (∃ z, P (r,z)) ∧ ∀ z, P (r,z) →
      0 ≤ RCLike.re (distanceSq z : ℂ) := by
    filter_upwards [h.small w univ univ_mem] with r hr
    exact ⟨⟨_,hr.choose_spec.2⟩,fun z _ => by simpa using dist_nonneg z⟩
  obtain ⟨z,hz⟩ := choice hp dist_expr ha
  refine ⟨z,?_,hz.mono fun _ e => e.1⟩
  intro i
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd : Continuous (distanceSq (I:=I)) := by unfold distanceSq; fun_prop
  have hh : 0 < ε^2/2 := by positivity
  have hv : {x : I → ℂ | distanceSq x < ε^2/2} ∈ 𝓝 0 :=
    hd.continuousAt.preimage_mem_nhds (gt_mem_nhds (by simpa [distanceSq] using hh))
  have ht : ∀ᶠ r in puncture, r^2 < ε^2/2 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (continuousAt_id.pow 2).eventually (gt_mem_nhds (by simpa using hh))
  filter_upwards [hz,h.small w _ hv,ht] with r hr he' ht'
  obtain ⟨x,hx,he⟩ := he'
  have h1 : distanceSq (down L r z) ≤ distanceSq x + r^2 := by simpa using hr.2 x he
  have h2 : ‖L.read r (z i)‖^2 ≤ distanceSq (down L r z) :=
    Finset.single_le_sum (f:=fun j => ‖down L r z j‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  change distanceSq x < ε^2/2 at hx
  rw [dist_zero_right]
  nlinarith

end Holomorphic

end MatrixComplexity.LimitedRandomness
