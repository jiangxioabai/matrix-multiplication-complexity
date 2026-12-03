import MatrixComplexityLean.AlgebraicBorderRank
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed derivatives and the border-rank limit in product verification

Two applications of the mean value theorem give the four-corner estimate.
Together with finite-coordinate separation from the rank locus, it yields
the last step of the verification reduction under a strip selection premise.
-/

namespace MatrixComplexity.MatrixProductVerification

open Filter Set
open scoped BigOperators Topology
open BilinearAlgorithms

/-- A linear map applied to the output coordinates preserves a coefficient
rank bound. The recovery of the tilted mixed derivative uses such a map. -/
theorem coefficientRankAtMost_outputLinear
    {I J L M : Type*} {K : Type*} [CommSemiring K]
    {T : I × (J × L) → K} {r : ℕ} (hT : CoefficientRankAtMost T r)
    (f : (L → K) →ₗ[K] (M → K)) :
    CoefficientRankAtMost (fun t : I × (J × M) =>
      f (fun z => T (t.1, t.2.1, z)) t.2.2) r := by
  rcases hT with ⟨ι, terms, a, b, c, hcard, h⟩
  refine ⟨ι, terms, a, b, fun s => f (c s), hcard, ?_⟩
  rintro ⟨i, j, k⟩
  have hrow : (fun z => T (i, j, z)) = ∑ s ∈ terms, (a s i * b s j) • c s := by
    funext z
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h (i, j, z)
  change f (fun z => T (i, j, z)) k = ∑ s ∈ terms, a s i * b s j * f (c s) k
  rw [hrow]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Regularity on the slices needed by the two mean value arguments. -/
structure RectangleRegular (f : ℝ → ℝ → ℝ) (a b c d : ℝ) : Prop where
  continuous_lower : ContinuousOn (fun x => f x c) (Icc a b)
  continuous_upper : ContinuousOn (fun x => f x d) (Icc a b)
  differentiable_lower : DifferentiableOn ℝ (fun x => f x c) (Ioo a b)
  differentiable_upper : DifferentiableOn ℝ (fun x => f x d) (Ioo a b)
  continuous_dx : ∀ x ∈ Ioo a b,
    ContinuousOn (fun y => deriv (fun z => f z y) x) (Icc c d)
  differentiable_dx : ∀ x ∈ Ioo a b,
    DifferentiableOn ℝ (fun y => deriv (fun z => f z y) x) (Ioo c d)

noncomputable def cornerDifference (f : ℝ → ℝ → ℝ) (a b c d : ℝ) : ℝ :=
  f b d - f b c - f a d + f a c

/-- The mixed derivative at an interior point equals the four-corner
difference divided by the area. -/
theorem exists_mixed_deriv_mul_area_eq_corners {f : ℝ → ℝ → ℝ}
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (h : RectangleRegular f a b c d) :
    ∃ x ∈ Ioo a b, ∃ y ∈ Ioo c d,
      (deriv (fun v => deriv (fun u => f u v) x) y) *
        (d - c) * (b - a) = cornerDifference f a b c d := by
  obtain ⟨x, hx, hslope⟩ :=
    exists_deriv_eq_slope (fun u => f u d - f u c) hab
      (h.continuous_upper.sub h.continuous_lower)
      (h.differentiable_upper.sub h.differentiable_lower)
  obtain ⟨y, hy, hdx⟩ :=
    exists_deriv_eq_slope (fun v => deriv (fun u => f u v) x) hcd
      (h.continuous_dx x hx) (h.differentiable_dx x hx)
  refine ⟨x, hx, y, hy, ?_⟩
  have hd := (h.differentiable_upper x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have hc := (h.differentiable_lower x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
  rw [hdx, div_mul_cancel₀ _ (sub_ne_zero.mpr hcd.ne'), ← deriv_sub hd hc]
  change deriv (fun u => f u d - f u c) x * (b - a) = cornerDifference f a b c d
  rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
  unfold cornerDifference
  ring

/-- A fixed rectangle cannot have a uniformly positive mixed derivative
while the values at its four corners tend to zero. -/
theorem not_eventually_mixed_deriv_ge_of_tendsto_corners
    {T : Type*} {l : Filter T} [l.NeBot] {f : T → ℝ → ℝ → ℝ}
    {a b c d δ : ℝ} (hab : a < b) (hcd : c < d) (hδ : 0 < δ)
    (hcorners : ∀ x ∈ ({a, b} : Set ℝ), ∀ y ∈ ({c, d} : Set ℝ),
      Tendsto (fun t => f t x y) l (𝓝 0))
    (hreg : ∀ᶠ t in l, RectangleRegular (f t) a b c d) :
    ¬ ∀ᶠ t in l, ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d,
      δ ≤ deriv (fun v => deriv (fun u => f t u v) x) y := by
  intro hpositive
  have hlimit : Tendsto (fun t => cornerDifference (f t) a b c d) l (𝓝 0) := by
    have hbd := hcorners b (by simp) d (by simp)
    have hbc := hcorners b (by simp) c (by simp)
    have had := hcorners a (by simp) d (by simp)
    have hac := hcorners a (by simp) c (by simp)
    simpa [cornerDifference] using ((hbd.sub hbc).sub had).add hac
  have hbound : ∀ᶠ t in l, δ * (d - c) * (b - a) ≤ cornerDifference (f t) a b c d := by
    filter_upwards [hreg, hpositive] with t ht hder
    obtain ⟨x, hx, y, hy, hcorner⟩ := exists_mixed_deriv_mul_area_eq_corners hab hcd ht
    rw [← hcorner]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hder x hx y hy) (sub_nonneg.mpr hcd.le))
      (sub_nonneg.mpr hab.le)
  exact (not_le_of_gt (mul_pos (mul_pos hδ (sub_pos.mpr hcd)) (sub_pos.mpr hab)))
    (le_of_tendsto_of_tendsto tendsto_const_nhds hlimit hbound)

section Coefficients

variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]

/-- Outside the closure of the rank locus, a fixed positive threshold
separates the target from every rank-bounded tensor in some coefficient. -/
theorem exists_coefficient_gap_of_not_mem_rankClosure {r : ℕ}
    {target : I × (J × L) → ℝ}
    (h : target ∉ closure {M | CoefficientRankAtMost M r}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ M, CoefficientRankAtMost M r →
      ∃ e, ε ≤ |M e - target e| := by
  classical
  rw [Metric.mem_closure_iff] at h
  push Not at h
  obtain ⟨ε, hε, hsep⟩ := h
  refine ⟨ε, hε, fun M hM => ?_⟩
  by_contra! hnear
  have hclose : dist M target < ε := by
    rw [dist_eq_norm, pi_norm_lt_iff hε]
    intro e
    simpa [Real.norm_eq_abs] using hnear e
  exact (not_lt_of_ge (hsep M hM)) (by simpa only [dist_comm] using hclose)

variable [DecidableEq I] [DecidableEq J] {V T : Type*}

/-- Fix every coordinate except an indicated left and right input
coordinate, and observe one output coordinate of the error. -/
def coordinateSlice (error : (I → ℝ) → (J → ℝ) → V → T → L → ℝ)
    (e : I × (J × L)) (x : I → ℝ) (y : J → ℝ) (v : V) (t : T) :
    ℝ → ℝ → ℝ :=
  fun a b => error (Function.update x e.1 a) (Function.update y e.2.1 b) v t e.2.2

/-- The coefficient of the mixed derivative of the error in the indicated
pair of coordinate directions. -/
noncomputable def mixedError (error : (I → ℝ) → (J → ℝ) → V → T → L → ℝ)
    (x : I → ℝ) (y : J → ℝ) (v : V) (t : T) (e : I × (J × L)) : ℝ :=
  deriv (fun b => deriv (fun a => coordinateSlice error e x y v t a b) (x e.1))
    (y e.2.1)

/-- The bilinear map described by a coefficient tensor in coordinate bases. -/
noncomputable def bilinearValue (target : I × (J × L) → ℝ)
    (x : I → ℝ) (y : J → ℝ) (k : L) : ℝ :=
  ∑ i, ∑ j, target (i, j, k) * x i * y j

omit [Fintype L] [DecidableEq J] in
private theorem hasDerivAt_bilinearValue_left (target : I × (J × L) → ℝ)
    (x : I → ℝ) (y : J → ℝ) (i : I) (k : L) (a : ℝ) :
    HasDerivAt (fun z => bilinearValue target (Function.update x i z) y k)
      (∑ j, target (i, j, k) * y j) a := by
  classical
  have h (s : I) : HasDerivAt
      (fun z => ∑ j, target (s, j, k) * Function.update x i z s * y j)
      (if s = i then ∑ j, target (i, j, k) * y j else 0) a := by
    by_cases hs : s = i
    · subst s
      have hpart (j : J) : HasDerivAt (fun z => target (i, j, k) * z * y j)
          (target (i, j, k) * y j) a :=
        (hasDerivAt_const_mul (x := a) (target (i, j, k))).mul_const (y j)
      simpa [Function.update_self] using
        HasDerivAt.fun_sum (u := (Finset.univ : Finset J)) (fun j _ => hpart j)
    · simp only [ite_eq_right hs, Function.update_of_ne hs]
      exact hasDerivAt_const a _
  change HasDerivAt (fun z => ∑ s, ∑ j,
    target (s, j, k) * Function.update x i z s * y j) _ a
  simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun s _ => h s)

omit [Fintype I] [Fintype L] [DecidableEq I] in
private theorem hasDerivAt_bilinearValue_leftSlope_right (target : I × (J × L) → ℝ)
    (y : J → ℝ) (i : I) (j : J) (k : L) (b : ℝ) :
    HasDerivAt (fun z => ∑ t, target (i, t, k) * Function.update y j z t)
      (target (i, j, k)) b := by
  classical
  have h (t : J) : HasDerivAt (fun z => target (i, t, k) * Function.update y j z t)
      (if t = j then target (i, j, k) else 0) b := by
    by_cases ht : t = j
    · subst t
      simpa [Function.update_self] using
        hasDerivAt_const_mul (x := b) (target (i, j, k))
    · simp only [ite_eq_right ht, Function.update_of_ne ht]
      exact hasDerivAt_const b _
  simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun t _ => h t)

/-- Subtracting the target map subtracts the corresponding coefficient from
the mixed derivative, with differentiability only near the chosen point. -/
theorem mixedError_sub_bilinearValue
    (f : (I → ℝ) → (J → ℝ) → V → T → L → ℝ)
    (target : I × (J × L) → ℝ) (x : I → ℝ) (y : J → ℝ) (v : V) (t : T)
    (e : I × (J × L))
    (hleft : ∀ᶠ b in 𝓝 (y e.2.1),
      DifferentiableAt ℝ (fun a => coordinateSlice f e x y v t a b) (x e.1))
    (hright : DifferentiableAt ℝ
      (fun b => deriv (fun a => coordinateSlice f e x y v t a b) (x e.1)) (y e.2.1)) :
    mixedError (fun x' y' v' t' k => f x' y' v' t' k - bilinearValue target x' y' k) x y v t e =
      mixedError f x y v t e - target e := by
  rcases e with ⟨i, j, k⟩
  let H : ℝ → ℝ → ℝ := coordinateSlice f (i, j, k) x y v t
  let B : ℝ → ℝ → ℝ := fun a b =>
    bilinearValue target (Function.update x i a) (Function.update y j b) k
  let slope : ℝ → ℝ := fun b => ∑ s, target (i, s, k) * Function.update y j b s
  change (deriv (fun b => deriv (fun a => H a b - B a b) (x i)) (y j)) =
    (deriv (fun b => deriv (fun a => H a b) (x i)) (y j)) - target (i, j, k)
  have heq : (fun b => deriv (fun a => H a b - B a b) (x i)) =ᶠ[𝓝 (y j)]
      (fun b => deriv (fun a => H a b) (x i) - slope b) := by
    filter_upwards [hleft] with b hb
    have hbB := hasDerivAt_bilinearValue_left target x (Function.update y j b) i k (x i)
    exact (hb.hasDerivAt.sub hbB).deriv
  exact ((hright.hasDerivAt.sub
    (hasDerivAt_bilinearValue_leftSlope_right target y i j k (y j))).congr_of_eventuallyEq
    heq).deriv

/-- Data from a fixed strip in the finite cover by signed coefficient gaps.
All four corner inputs must lie in the domain of convergence. -/
structure SignedGapRectangle (error : (I → ℝ) → (J → ℝ) → V → T → L → ℝ)
    (X : Set (I → ℝ)) (Y : Set (J → ℝ)) (W : Set V) (l : Filter T) where
  coefficient : I × (J × L)
  leftBase : I → ℝ
  rightBase : J → ℝ
  tilt : V
  tilt_mem : tilt ∈ W
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  left_nonempty : a < b
  right_nonempty : c < d
  left_mem : ∀ z ∈ Icc a b, Function.update leftBase coefficient.1 z ∈ X
  right_mem : ∀ z ∈ Icc c d, Function.update rightBase coefficient.2.1 z ∈ Y
  sign : ℝ
  gap : ℝ
  gap_pos : 0 < gap
  regular : ∀ᶠ t in l, RectangleRegular
    (fun u v => sign * coordinateSlice error coefficient leftBase rightBase tilt t u v) a b c d
  gap_le : ∀ᶠ t in l, ∀ u ∈ Ioo a b, ∀ v ∈ Ioo c d,
    gap ≤ deriv (fun w => deriv
      (fun z => sign * coordinateSlice error coefficient leftBase rightBase tilt t z w) u) v

/-- The mixed derivative tensors of the selected maps force a border-rank
bound on their bilinear limit once stable signed rectangles can be selected.
For the paper the filter is the positive-side limit of the tilt parameter,
and the needed selection is the first band of a compatible cell decomposition. -/
theorem mem_rankClosure_of_mixed_deriv_strips
    (error : (I → ℝ) → (J → ℝ) → V → T → L → ℝ)
    (target : I × (J × L) → ℝ) (r : ℕ)
    (X : Set (I → ℝ)) (Y : Set (J → ℝ)) (W : Set V) {l : Filter T} [l.NeBot]
    (hconv : ∀ x ∈ X, ∀ y ∈ Y, ∀ v ∈ W, ∀ k,
      Tendsto (fun t => error x y v t k) l (𝓝 0))
    (hrank : ∀ᶠ t in l, ∀ x ∈ X, ∀ y ∈ Y, ∀ v ∈ W,
      CoefficientRankAtMost (fun e => target e + mixedError error x y v t e) r)
    (hselect : ∀ ε : ℝ, 0 < ε →
      (∀ᶠ t in l, ∀ x ∈ X, ∀ y ∈ Y, ∀ v ∈ W,
        ∃ e, ε ≤ |mixedError error x y v t e|) →
      Nonempty (SignedGapRectangle error X Y W l)) :
    target ∈ closure {M | CoefficientRankAtMost M r} := by
  by_contra h
  obtain ⟨ε, hε, hgap⟩ := exists_coefficient_gap_of_not_mem_rankClosure h
  have hsep : ∀ᶠ t in l, ∀ x ∈ X, ∀ y ∈ Y, ∀ v ∈ W,
      ∃ e, ε ≤ |mixedError error x y v t e| := by
    filter_upwards [hrank] with t ht
    intro x hx y hy v hv
    simpa only [add_sub_cancel_left] using hgap _ (ht x hx y hy v hv)
  obtain ⟨rect⟩ := hselect ε hε hsep
  have hcorners : ∀ u ∈ ({rect.a, rect.b} : Set ℝ), ∀ v ∈ ({rect.c, rect.d} : Set ℝ),
      Tendsto (fun t => rect.sign *
        coordinateSlice error rect.coefficient rect.leftBase rect.rightBase rect.tilt t u v)
        l (𝓝 0) := by
    intro u hu v hv
    have hu' : u ∈ Icc rect.a rect.b := by
      simp only [mem_insert_iff, mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · exact left_mem_Icc.mpr rect.left_nonempty.le
      · exact right_mem_Icc.mpr rect.left_nonempty.le
    have hv' : v ∈ Icc rect.c rect.d := by
      simp only [mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · exact left_mem_Icc.mpr rect.right_nonempty.le
      · exact right_mem_Icc.mpr rect.right_nonempty.le
    have huX := rect.left_mem u hu'
    have hvY := rect.right_mem v hv'
    have hsign : Tendsto (fun _ : T => rect.sign) l (𝓝 rect.sign) := tendsto_const_nhds
    simpa only [coordinateSlice, mul_zero] using
      hsign.mul (hconv _ huX _ hvY _ rect.tilt_mem rect.coefficient.2.2)
  exact not_eventually_mixed_deriv_ge_of_tendsto_corners rect.left_nonempty
    rect.right_nonempty rect.gap_pos hcorners rect.regular rect.gap_le

/-- Apply the border-rank argument to genuine mixed derivatives of selected
maps converging to a bilinear map. The strip hypothesis concerns the error
from that map, while the rank hypothesis concerns the selected maps directly. -/
theorem mem_rankClosure_of_selected_mixed_derivatives
    (selected : (I → ℝ) → (J → ℝ) → V → T → L → ℝ)
    (target : I × (J × L) → ℝ) (r : ℕ)
    (X : Set (I → ℝ)) (Y : Set (J → ℝ)) (W : Set V) {l : Filter T} [l.NeBot]
    (hconv : ∀ x ∈ X, ∀ y ∈ Y, ∀ v ∈ W, ∀ k,
      Tendsto (fun t => selected x y v t k) l (𝓝 (bilinearValue target x y k)))
    (hderiv : ∀ᶠ t in l, ∀ x ∈ X, ∀ y ∈ Y, ∀ v ∈ W, ∀ e : I × (J × L),
      (∀ᶠ b in 𝓝 (y e.2.1), DifferentiableAt ℝ
        (fun a => coordinateSlice selected e x y v t a b) (x e.1)) ∧
      DifferentiableAt ℝ (fun b => deriv
        (fun a => coordinateSlice selected e x y v t a b) (x e.1)) (y e.2.1))
    (hrank : ∀ᶠ t in l, ∀ x ∈ X, ∀ y ∈ Y, ∀ v ∈ W,
      CoefficientRankAtMost (mixedError selected x y v t) r)
    (hselect : let error := fun x y v t k => selected x y v t k - bilinearValue target x y k
      ∀ ε : ℝ, 0 < ε →
        (∀ᶠ t in l, ∀ x ∈ X, ∀ y ∈ Y, ∀ v ∈ W,
          ∃ e, ε ≤ |mixedError error x y v t e|) →
        Nonempty (SignedGapRectangle error X Y W l)) :
    target ∈ closure {M | CoefficientRankAtMost M r} := by
  let error := fun x y v t k => selected x y v t k - bilinearValue target x y k
  apply mem_rankClosure_of_mixed_deriv_strips error target r X Y W _ _ hselect
  · intro x hx y hy v hv k
    have hc : Tendsto (fun _ : T => bilinearValue target x y k) l
        (𝓝 (bilinearValue target x y k)) := tendsto_const_nhds
    simpa only [error, sub_self] using (hconv x hx y hy v hv k).sub hc
  · filter_upwards [hderiv, hrank] with t hd hr
    intro x hx y hy v hv
    have heq : (fun e => target e + mixedError error x y v t e) =
        mixedError selected x y v t := by
      funext e
      obtain ⟨hleft, hright⟩ := hd x hx y hy v hv e
      change target e + mixedError (fun x' y' v' t' k =>
        selected x' y' v' t' k - bilinearValue target x' y' k) x y v t e = _
      rw [mixedError_sub_bilinearValue selected target x y v t e hleft hright]
      ring
    rw [heq]
    exact hr x hx y hy v hv

end Coefficients

end MatrixComplexity.MatrixProductVerification
