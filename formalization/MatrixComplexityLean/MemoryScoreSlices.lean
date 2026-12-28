import MatrixComplexityLean.MemoryVariations
import MatrixComplexityLean.MemoryRecomputationMixedCircuit

/-! # Coordinate slices for all rectangular product coefficients -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open Functional DeltaRule

def lx : Raw n d → XSide n d → ℝ
  | .inl a,i => if i = a then 1 else 0
  | .inr _,_ => 0

def ry : Raw n d → YSide n d → ℝ
  | .inl _,_ => 0
  | .inr b,j => if (j.1,j.2.succ) = b then 1 else 0

def slice (i : XSide n d) (j : YSide n d) (s t : ℝ) : Data (Arg n d) :=
  Sum.elim (fun a => 0 + s * lx a i + t * ry a j) 0

theorem slice_score (i : XSide n d) (j : YSide n d) (a b : Row n) (s t : ℝ) :
    score (raw (slice i j s t)) a b =
      if i.1 = a ∧ i.2 = j.1 ∧ j.2.succ = b then s*t else 0 := by
  unfold score
  rw [Finset.sum_eq_single i.2]
  · simp only [raw,slice,Sum.elim_inl,lx,ry,Prod.mk.injEq,Prod.ext_iff,ite_true,
      zero_add,mul_zero,add_zero]
    split_ifs <;> simp_all <;> grind
  · intro u _ hu
    have he : i ≠ (a,u) := fun e => hu (congrArg Prod.snd e).symm
    simp [raw,slice,lx,ry,he]
  · simp

theorem slice_diff (i : XSide n d) (j : YSide n d) (o : Output n) :
    SliceJet (fun s t => diffs o (slice i j s t)) 0 0 0 (rectangularCoefficients i j o) := by
  have e : (fun s t => diffs o (slice i j s t)) =
      (fun s t => s * (t * rectangularCoefficients i j o)) := by
    funext s t
    simp [diffs,delta,slice_score,rectangularCoefficients]
  rw [e]
  let c := rectangularCoefficients i j o
  have h (t : ℝ) : HasDerivAt (fun s => s * (t * c)) (t*c) 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const (t*c)
  refine ⟨by simp,by simpa only [zero_mul] using h 0,?_,?_,?_⟩
  · simp only [zero_mul]
    exact hasDerivAt_const _ _
  · exact Filter.Eventually.of_forall fun t => (h t).differentiableAt
  · have eq : leftSlope (fun s t => s * (t*c)) = fun t => t*c := funext fun t => (h t).deriv
    rw [eq]
    simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const c

theorem score_surjective (n : ℕ) (hd : 0 < d) :
    Function.Surjective (observe (diffs (n := n) (d := d))) := by
  let r : Fin d := ⟨0,hd⟩
  have hm (o : Output n) : ∃ θ : Observer (Arg n d), ∀ a : Output n,
      observe diffs θ a = if o = a then 1 else 0 := by
    obtain ⟨θ,hθ⟩ := mixed_observation (slice (o.1,r) (r,o.2))
    refine ⟨θ,fun a => ?_⟩
    have e := hθ (diffs a) _ _ _ _ (slice_diff (o.1,r) (r,o.2) a)
    change θ _ = _
    rw [e]
    simp [rectangularCoefficients,Prod.ext_iff]
  choose θ hθ using hm
  intro v
  refine ⟨∑ o, v o • θ o,?_⟩
  rw [map_sum]
  ext a
  simp [Finset.sum_apply,hθ]

end MatrixComplexity.MemoryRecomputationAttention
