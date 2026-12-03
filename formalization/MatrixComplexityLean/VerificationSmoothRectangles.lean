import MatrixComplexityLean.VerificationBorderLimit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Regularity on the closed rectangles used in the verification proof

A twice continuously differentiable function on an open neighborhood of a
rectangle satisfies the six regularity conditions of the four-corner bound.
-/

namespace MatrixComplexity.MatrixProductVerification

open Filter Set
open scoped ContDiff Topology

private theorem contDiffAt_horizontal {f : ℝ × ℝ → ℝ} {x y : ℝ} {n : ℕ∞ω}
    (hf : ContDiffAt ℝ n f (x, y)) :
    ContDiffAt ℝ n (fun u => f (u, y)) x :=
  hf.comp x (contDiffAt_id.prodMk contDiffAt_const)

private theorem contDiffAt_vertical {f : ℝ × ℝ → ℝ} {x y : ℝ} {n : ℕ∞ω}
    (hf : ContDiffAt ℝ n f (x, y)) :
    ContDiffAt ℝ n (fun v => f (x, v)) y :=
  hf.comp y (contDiffAt_const.prodMk contDiffAt_id)

private theorem horizontal_deriv_eq_fderiv {f : ℝ × ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (x, y)) :
    deriv (fun u => f (u, y)) x = fderiv ℝ f (x, y) (1, 0) := by
  have hline : HasDerivAt (fun u : ℝ => (u, y)) (1, 0) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  exact (hf.hasFDerivAt.comp_hasDerivAt x hline).deriv

/-- The first partial derivative is differentiable in the other coordinate
when the original map is (C^2) in an open neighborhood. -/
theorem contDiffAt_one_partial_of_contDiffAt_two {f : ℝ × ℝ → ℝ} {x y : ℝ}
    (hf : ∀ᶠ p in 𝓝 (x, y), ContDiffAt ℝ ((1 : ℕ∞ω) + 1) f p) :
    ContDiffAt ℝ 1 (fun v => deriv (fun u => f (u, v)) x) y := by
  have hbase := hf.self_of_nhds
  have hD : ContDiffAt ℝ 1 (fun p => fderiv ℝ f p (1, 0)) (x, y) :=
    hbase.fderiv_right_succ.clm_apply contDiffAt_const
  have hvertical : Tendsto (fun v : ℝ => (x, v)) (𝓝 y) (𝓝 (x, y)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  refine (contDiffAt_vertical hD).congr_of_eventuallyEq ?_
  filter_upwards [hvertical.eventually hf] with v hv
  exact horizontal_deriv_eq_fderiv (hv.differentiableAt (by simp))

/-- On an open neighborhood of a closed rectangle, local (C^2) regularity
supplies the assumptions of the iterated mean value theorem. -/
theorem RectangleRegular.of_contDiffAt_two {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : IsOpen S) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hrect : Icc a b ×ˢ Icc c d ⊆ S)
    (hf : ∀ p ∈ S, ContDiffAt ℝ ((1 : ℕ∞ω) + 1) f p) :
    RectangleRegular (fun u v => f (u, v)) a b c d := by
  have hrow (u : ℝ) (hu : u ∈ Icc a b) (v : ℝ) (hv : v ∈ Icc c d) :
      ContDiffAt ℝ ((1 : ℕ∞ω) + 1) (fun x => f (x, v)) u :=
    contDiffAt_horizontal (hf _ (hrect ⟨hu, hv⟩))
  have hpartial (u : ℝ) (hu : u ∈ Icc a b) (v : ℝ) (hv : v ∈ Icc c d) :
      ContDiffAt ℝ 1 (fun y => deriv (fun x => f (x, y)) u) v := by
    have hm : (u, v) ∈ S := hrect ⟨hu, hv⟩
    have hnear : ∀ᶠ p in 𝓝 (u, v), p ∈ S := hS.mem_nhds hm
    exact contDiffAt_one_partial_of_contDiffAt_two (hnear.mono (fun p hp => hf p hp))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    exact (hrow u hu c ⟨le_rfl, hcd⟩).continuousAt.continuousWithinAt
  · intro u hu
    exact (hrow u hu d ⟨hcd, le_rfl⟩).continuousAt.continuousWithinAt
  · intro u hu
    exact DifferentiableAt.differentiableWithinAt
      ((hrow u (Ioo_subset_Icc_self hu) c ⟨le_rfl, hcd⟩).differentiableAt (by simp))
  · intro u hu
    exact DifferentiableAt.differentiableWithinAt
      ((hrow u (Ioo_subset_Icc_self hu) d ⟨hcd, le_rfl⟩).differentiableAt (by simp))
  · intro u hu v hv
    exact (hpartial u (Ioo_subset_Icc_self hu) v hv).continuousAt.continuousWithinAt
  · intro u hu v hv
    exact DifferentiableAt.differentiableWithinAt
      (hpartial u (Ioo_subset_Icc_self hu) v (Ioo_subset_Icc_self hv)).differentiableAt_one

variable {I J L V T : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Varying one coordinate in each input is a smooth map into the whole
input space. -/
theorem contDiffAt_coordinateSlice
    (f : (I → ℝ) → (J → ℝ) → V → T → L → ℝ)
    (e : I × (J × L)) (x : I → ℝ) (y : J → ℝ) (v : V) (t : T)
    (p : ℝ × ℝ) {n : ℕ∞ω}
    (hf : ContDiffAt ℝ n (fun w : (I → ℝ) × (J → ℝ) => f w.1 w.2 v t e.2.2)
      (Function.update x e.1 p.1, Function.update y e.2.1 p.2)) :
    ContDiffAt ℝ n (fun w : ℝ × ℝ => coordinateSlice f e x y v t w.1 w.2) p := by
  have hleft : ContDiff ℝ n (fun u : ℝ × ℝ => Function.update x e.1 u.1) :=
    (contDiff_update n x e.1).comp contDiff_fst
  have hright : ContDiff ℝ n (fun u : ℝ × ℝ => Function.update y e.2.1 u.2) :=
    (contDiff_update n y e.2.1).comp contDiff_snd
  exact hf.comp p (hleft.prodMk hright).contDiffAt

/-- The original local smoothness supplies both ordinary derivatives used
to subtract a bilinear target's coefficient. -/
theorem coordinateSlice_derivatives_of_contDiffAt_two
    (f : (I → ℝ) → (J → ℝ) → V → T → L → ℝ)
    (e : I × (J × L)) (x : I → ℝ) (y : J → ℝ) (v : V) (t : T)
    (hf : ∀ᶠ w : (I → ℝ) × (J → ℝ) in 𝓝 (x, y),
      ContDiffAt ℝ ((1 : ℕ∞ω) + 1) (fun u : (I → ℝ) × (J → ℝ) => f u.1 u.2 v t e.2.2) w) :
    (∀ᶠ b in 𝓝 (y e.2.1),
      DifferentiableAt ℝ (fun a => coordinateSlice f e x y v t a b) (x e.1)) ∧
    DifferentiableAt ℝ (fun b => deriv (fun a => coordinateSlice f e x y v t a b) (x e.1)) (y e.2.1) := by
  let put (p : ℝ × ℝ) : (I → ℝ) × (J → ℝ) :=
    (Function.update x e.1 p.1, Function.update y e.2.1 p.2)
  have hput : Continuous put :=
    ((contDiff_update (𝕜 := ℝ) 0 x e.1).continuous.comp continuous_fst).prodMk
      ((contDiff_update (𝕜 := ℝ) 0 y e.2.1).continuous.comp continuous_snd)
  have hbase : put (x e.1, y e.2.1) = (x, y) := by
    simp [put, Function.update_eq_self]
  have htend : Tendsto put (𝓝 (x e.1, y e.2.1)) (𝓝 (x, y)) := by
    have hcont : ContinuousAt put (x e.1, y e.2.1) := hput.continuousAt
    change Tendsto put (𝓝 (x e.1, y e.2.1)) (𝓝 (put (x e.1, y e.2.1))) at hcont
    rwa [hbase] at hcont
  let slice (w : ℝ × ℝ) := coordinateSlice f e x y v t w.1 w.2
  have hsmooth : ∀ᶠ p in 𝓝 (x e.1, y e.2.1), ContDiffAt ℝ ((1 : ℕ∞ω) + 1) slice p :=
    (htend.eventually hf).mono fun _ hp => contDiffAt_coordinateSlice f e x y v t _ hp
  constructor
  · have hvertical : Tendsto (fun b : ℝ => (x e.1, b)) (𝓝 (y e.2.1))
        (𝓝 (x e.1, y e.2.1)) := (continuous_const.prodMk continuous_id).continuousAt
    exact (hvertical.eventually hsmooth).mono fun _ hp =>
      (contDiffAt_horizontal hp).differentiableAt (by simp)
  · exact (contDiffAt_one_partial_of_contDiffAt_two hsmooth).differentiableAt_one

end MatrixComplexity.MatrixProductVerification
