import MatrixComplexityLean.HigherAdjoint

/-! # Three products suffice in the forward and reverse passes together -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


namespace Nonscalar

variable {U V W : Space X} {f g : Val X} {t : ℕ}

variable [DecidableEq X]

theorem Plan.backward (p : Plan s U) (q : Plan t W) (h : U ≤ W) {z : FieldVec X}
    (hz : z ∈ adjoint U W) : ∃ V, Plan (t+2*s) V ∧ ∀ i, z i ∈ V := by
  induction p generalizing W t z with
  | start => exact ⟨_,by simpa using q,adjoint_base hz⟩
  | weaken _ he ih =>
    obtain ⟨V,hv,hg⟩ := ih q h hz
    exact ⟨V,hv.weaken (by omega),hg⟩
  | @step s U f g p hf hg ih =>
    have ht := smooth_product (p.smooth hf) (p.smooth hg)
    obtain ⟨y,hy,v,hv,rfl⟩ := collect p ht.1 hz
    have hu := (sub_join U (f*g)).trans h
    let V := joinOne W (v*f)
    let R := joinOne V (v*g)
    have h₁ : W ≤ V := sub_join _ _
    have h₂ : V ≤ R := sub_join _ _
    have h₃ : W ≤ R := h₁.trans h₂
    have hq : Plan (t+1+1) R :=
      (q.step hv (hu hf)).step (h₁ hv) (h₁ (hu hg))
    have hw : y + weight v (f*g) ∈ adjoint U R := by
      have h₄ : weight v (f*g) = weight (v*g) f + weight (v*f) g := by
        funext i x
        simp only [weight,Pi.add_apply,Pi.mul_apply,ht.2]
        ring
      rw [h₄]
      exact Submodule.add_mem _ (adjoint_mono h₃ hy)
        (Submodule.add_mem _ (weight_mem hf (last_mem _ _)) (weight_mem hg (h₂ (last_mem _ _))))
    rw [show t+2*(s+1)=t+1+1+2*s by omega]
    exact ih hq (hu.trans h₃) hw

theorem reverse (h : Produces (fun x (_ : Unit) => f x) s) :
    Produces (fun x i => grad f i x) (3*s) := by
  obtain ⟨U,p,hf⟩ := h
  have ht : grad f ∈ adjoint U U := by
    have hh := weight_mem (hf ()) (p.const 1)
    rwa [show weight (fun _ => 1) f = grad f by
      funext i x; simp [weight]] at hh
  obtain ⟨V,hv,hg⟩ := p.backward p le_rfl ht
  exact ⟨V,hv.weaken (by omega),hg⟩

end Nonscalar

end MatrixComplexity.TensorAttention
