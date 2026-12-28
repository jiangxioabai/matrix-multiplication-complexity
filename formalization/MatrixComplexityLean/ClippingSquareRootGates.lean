import MatrixComplexityLean.VerificationGateRegularity
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Square-root gates in the per-example clipping model

On an open path where the radicand is strictly positive, the square-root
gate can participate in the shared first and second derivative analysis.
A radicand identically zero on the path can be replaced by a constant.
-/

namespace MatrixComplexity.PerExampleGradientClipping

open MatrixProductVerification.AnalyticRank Filter Set
open scoped ContDiff Topology

noncomputable def squareRoot : Unary :=
  ⟨Real.sqrt, fun x => 1 / (2 * Real.sqrt x), fun x => -1 / (4 * (Real.sqrt x) ^ 3)⟩

theorem squareRoot_derivativeDataAt {a : ℝ} (ha : 0 < a) : squareRoot.DerivativeDataAt a := by
  refine ⟨?_, ?_⟩
  · filter_upwards [Ioi_mem_nhds ha] with z hz
    exact Real.hasDerivAt_sqrt (ne_of_gt hz)
  · have hs : Real.sqrt a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
    have hs₂ : 2 * Real.sqrt a ≠ 0 := mul_ne_zero (by norm_num) hs
    have hf := (hasDerivAt_const a (1 : ℝ)).div ((Real.hasDerivAt_sqrt ha.ne').const_mul 2) hs₂
    change HasDerivAt (fun x => 1 / (2 * Real.sqrt x)) (-1 / (4 * (Real.sqrt a) ^ 3)) a
    convert hf using 1
    field_simp [hs]
    <;> ring

def clipRegularAt {X : Type*} (base : X → ℝ) {n : ℕ} : Program X n → Prop
  | .empty => True
  | .push prev gate => clipRegularAt base prev ∧ match gate with
    | .unary op a => op = squareRoot ∧ 0 < prev.eval base a
    | .binary op _ b => op = Binary.mul ∨ (op = Binary.div ∧ prev.eval base b ≠ 0)
    | _ => True

theorem hasDerivativeDataAt_of_clipRegularAt {X : Type*} {n : ℕ} (P : Program X n)
    (base : X → ℝ) (h : clipRegularAt base P) : P.HasDerivativeDataAt base := by
  induction P with
  | empty => trivial
  | push prev gate ih =>
    refine ⟨ih h.1, ?_⟩
    cases gate with
    | unary op a =>
      rcases h.2 with ⟨rfl, ha⟩
      exact squareRoot_derivativeDataAt ha
    | binary op a b =>
      rcases h.2 with rfl | ⟨rfl, hb⟩
      · exact Binary.mul_derivativeDataAt _ _
      · exact Binary.div_derivativeDataAt _ hb
    | constant _ => trivial
    | input _ => trivial
    | add _ _ => trivial
    | sub _ _ => trivial

theorem contDiffAt_eval_of_clipRegularAt {X : Type*} [Fintype X] {n : ℕ} {order : ℕ∞ω}
    (P : Program X n) (base : X → ℝ) (h : clipRegularAt base P) (g : Fin n) :
    ContDiffAt ℝ order (fun value => P.eval value g) base := by
  induction P with
  | empty => exact Fin.elim0 g
  | push prev gate ih =>
    have hprev := ih h.1
    refine Fin.cases ?_ hprev g
    cases gate with
    | constant a => exact contDiffAt_const
    | input x => exact contDiffAt_apply ℝ ℝ x base
    | add a b => exact (hprev a).add (hprev b)
    | sub a b => exact (hprev a).sub (hprev b)
    | unary op a =>
      rcases h.2 with ⟨rfl, ha⟩
      exact (Real.contDiffAt_sqrt ha.ne').comp base (hprev a)
    | binary op a b =>
      rcases h.2 with rfl | ⟨rfl, hb⟩
      · exact (hprev a).mul (hprev b)
      · exact (hprev a).div (hprev b) hb

/-- A nonnegative radicand on a nonempty open path permits either a
constant-zero replacement on that path or restriction to an open path
where the radicand is strictly positive. -/
theorem sqrt_open_path {X : Type*} [TopologicalSpace X] {U : Set X} {f : X → ℝ}
    (hU : IsOpen U) (hne : U.Nonempty) (hf : ContinuousOn f U) (hdom : ∀ x ∈ U, 0 ≤ f x) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ((∀ x ∈ V, 0 < f x) ∨ (∀ x ∈ V, Real.sqrt (f x) = 0)) := by
  by_cases hpos : ∃ x ∈ U, 0 < f x
  · obtain ⟨x, hx, hfx⟩ := hpos
    refine ⟨U ∩ f ⁻¹' Ioi 0, inter_subset_left, ?_, ⟨x, hx, hfx⟩, Or.inl (fun _ hy => hy.2)⟩
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hUy : U ∈ 𝓝 y := hU.mem_nhds hy.1
    have hnear : f ⁻¹' Ioi (0 : ℝ) ∈ 𝓝 y :=
      (hf.continuousAt hUy).eventually (Ioi_mem_nhds hy.2)
    exact inter_mem hUy hnear
  · refine ⟨U, Subset.rfl, hU, hne, Or.inr (fun x hx => ?_)⟩
    have hzero : f x = 0 := le_antisymm (le_of_not_gt (fun hp => hpos ⟨x, hx, hp⟩)) (hdom x hx)
    simp [hzero]

end MatrixComplexity.PerExampleGradientClipping
