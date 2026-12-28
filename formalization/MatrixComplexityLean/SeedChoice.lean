import MatrixComplexityLean.SeedEnvelope

/-! # Choosing a definable near-maximal nonpositive critical value -/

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

namespace Link

variable {R b c t : ℝ} {x y z g : I → ℝ}

variable (V : Valley I J R) (w : I → ℝ)

theorem energy_expr : Expr realOps (fun y : Sample ℝ (I⊕J) => energy V w y.1 y.2) := by
  have ht : Expr realOps (fun y : Sample ℝ (I⊕J) => y.1) := Expr.time
  have he : ExprVec realOps (fun y : Sample ℝ (I⊕J) => left y.2) := fun i => Expr.var (I:=I⊕J) (.inl i)
  have hv : ExprVec realOps (fun y : Sample ℝ (I⊕J) => right y.2) := fun i => Expr.var (I:=I⊕J) (.inr i)
  have hw : ExprVec realOps (fun _ : Sample ℝ (I⊕J) => w) := fun i => Expr.const (w i)
  exact V.expr.sub (ht.mul ((Expr.dot hw he).add ((Expr.dot hv hv).div (Expr.const 2))))

theorem residual_expr :
    ExprVec realOps (fun y : Sample ℝ (I⊕J) => residual V w y.1 y.2) := by
  have ht : Expr realOps (fun y : Sample ℝ (I⊕J) => y.1) := Expr.time
  intro i
  refine (V.expr_grad i).sub (ht.mul ?_)
  cases i with
  | inl i => exact Expr.const (w i)
  | inr j => exact Expr.var (I:=I⊕J) (.inr j)

theorem candidate_test : Test realOps (candidate V w) := by
  have hy : ExprVec realOps (fun y : Sample ℝ (I⊕J) => y.2) := fun i => Expr.var i
  exact (Test.le (Expr.dot hy hy) (Expr.const R)).both
    ((Test.le (energy_expr V w) (Expr.const 0)).both
      (Test.all fun i => Test.eq ((Expr.const R).mul (residual_expr V w i))
        ((Expr.dot hy (residual_expr V w)).mul (Expr.var i))))

variable {L : Lens ℝ K}

theorem select (top : NoRetraction) (hR : 0 < R) (choice : Skolem realOps L) :
    ∃ z : I⊕J → K, (∀ᶠ t in puncture, candidate V w (t,down L t z)) ∧
      Vanishes (fun t => energy V w t (down L t z) / t) := by
  have he := envelope V w top hR zero_lt_one
  have hn : ∀ᶠ t in puncture, (∃ z, candidate V w (t,z)) ∧
      ∀ z, candidate V w (t,z) → 0 ≤ -energy V w t z :=
    he.mono fun _ h => ⟨⟨_,h.choose_spec.1⟩,fun _ hz => neg_nonneg.mpr hz.2.1⟩
  obtain ⟨z,hz⟩ := choice (candidate_test V w) (energy_expr V w).neg hn
  refine ⟨z,hz.mono fun _ e => e.1,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    let ε := -b/2
    have hp : 0 < ε := by unfold ε; linarith
    filter_upwards [hz,envelope V w top hR hp,self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hp)] with t ht hu h₀ h₁
    have h : 0<t := h₀
    obtain ⟨u,hc,hm⟩ := hu
    have hg : -energy V w t (down L t z) ≤ -energy V w t u + t^2 := ht.2 u hc
    apply (lt_div_iff₀ h).mpr
    have hk : t < ε := h₁
    unfold ε at hk hm
    nlinarith [mul_lt_mul_of_pos_left hk h]
  · intro b hb
    filter_upwards [hz,self_mem_nhdsWithin] with t ht h₀
    exact (div_nonpos_of_nonpos_of_nonneg ht.1.2.1 (le_of_lt h₀)).trans_lt hb

end Link

end MatrixComplexity.LimitedRandomness
