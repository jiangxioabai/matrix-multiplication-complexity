import MatrixComplexityLean.DeltaNormalizedKeys
import MatrixComplexityLean.DeltaRuleReduction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Mixed derivatives of the restricted delta-rule readouts

We run the actual normalized-key transitions, starting with the state after
the load steps. A scalar state entry is tracked by its value, its two first
partial derivatives and its mixed derivative at the origin. This connects the
real-valued readouts in Section 5.2 to the finite coefficient recurrence.
-/

namespace MatrixComplexity.DeltaRule

open scoped BigOperators

/-- The mixed derivative used here takes the `x` derivative first. -/
noncomputable def mixedPartialAtOrigin (f : ℝ → ℝ → ℝ) : ℝ :=
  deriv (fun y => deriv (fun x => f x y) 0) 0

/-- Four coefficients, with the `x` derivative defined along the `y` axis. -/
structure HasXYJet (f : ℝ → ℝ → ℝ) (value dx dy mixed : ℝ) : Prop where
  value_at_origin : f 0 0 = value
  y_axis : HasDerivAt (fun y => f 0 y) dy 0
  x_derivative : ∃ d : ℝ → ℝ,
    d 0 = dx ∧ (∀ y, HasDerivAt (fun x => f x y) (d y) 0) ∧ HasDerivAt d mixed 0

namespace HasXYJet

theorem mixedPartialAtOrigin_eq {f : ℝ → ℝ → ℝ} {value dx dy mixed : ℝ}
    (h : HasXYJet f value dx dy mixed) : mixedPartialAtOrigin f = mixed := by
  obtain ⟨d, _, hd, hm⟩ := h.x_derivative
  unfold mixedPartialAtOrigin
  simp_rw [fun y => (hd y).deriv]
  exact hm.deriv

private theorem constantJet (a : ℝ) : HasXYJet (fun _ _ => a) a 0 0 0 := by
  refine ⟨rfl, hasDerivAt_const 0 a, fun _ => 0, rfl, ?_, hasDerivAt_const 0 0⟩
  intro y
  exact hasDerivAt_const 0 a

private theorem xCurve {f : ℝ → ℝ} {a d : ℝ} (ha : f 0 = a) (h : HasDerivAt f d 0) :
    HasXYJet (fun x _ => f x) a d 0 0 :=
  ⟨ha, hasDerivAt_const 0 (f 0), fun _ => d, rfl, fun _ => h, hasDerivAt_const 0 d⟩

private theorem yCurve {f : ℝ → ℝ} {a d : ℝ} (ha : f 0 = a) (h : HasDerivAt f d 0) :
    HasXYJet (fun _ y => f y) a 0 d 0 :=
  ⟨ha, h, fun _ => 0, rfl, fun y => hasDerivAt_const 0 (f y), hasDerivAt_const 0 0⟩

private theorem mul {f₁ f₂ : ℝ → ℝ → ℝ} {a₁ x₁ y₁ m₁ a₂ x₂ y₂ m₂ : ℝ}
    (h₁ : HasXYJet f₁ a₁ x₁ y₁ m₁) (h₂ : HasXYJet f₂ a₂ x₂ y₂ m₂) :
    HasXYJet (fun x y => f₁ x y * f₂ x y) (a₁ * a₂) (x₁ * a₂ + a₁ * x₂)
      (y₁ * a₂ + a₁ * y₂) (m₁ * a₂ + x₁ * y₂ + y₁ * x₂ + a₁ * m₂) := by
  refine ⟨by rw [h₁.value_at_origin, h₂.value_at_origin], ?_, ?_⟩
  · simpa only [h₁.value_at_origin, h₂.value_at_origin] using h₁.y_axis.fun_mul h₂.y_axis
  · obtain ⟨d₁, hd₁, hx₁, hm₁⟩ := h₁.x_derivative
    obtain ⟨d₂, hd₂, hx₂, hm₂⟩ := h₂.x_derivative
    refine ⟨fun y => d₁ y * f₂ 0 y + f₁ 0 y * d₂ y, ?_, ?_, ?_⟩
    · simp only [hd₁, hd₂, h₁.value_at_origin, h₂.value_at_origin]
    · intro y
      exact (hx₁ y).fun_mul (hx₂ y)
    · have hl : HasDerivAt (fun y => d₁ y * f₂ 0 y) (m₁ * a₂ + x₁ * y₂) 0 := by
        simpa only [h₂.value_at_origin, hd₁] using hm₁.fun_mul h₂.y_axis
      have hr : HasDerivAt (fun y => f₁ 0 y * d₂ y) (y₁ * x₂ + a₁ * m₂) 0 := by
        simpa only [h₁.value_at_origin, hd₂] using h₁.y_axis.fun_mul hm₂
      simpa only [add_assoc] using HasDerivAt.fun_add hl hr

private theorem sum {I : Type*} [Fintype I] {f : I → ℝ → ℝ → ℝ}
    {a dx dy mixed : I → ℝ} (h : ∀ i, HasXYJet (f i) (a i) (dx i) (dy i) (mixed i)) :
    HasXYJet (fun x y => ∑ i, f i x y) (∑ i, a i) (∑ i, dx i) (∑ i, dy i) (∑ i, mixed i) := by
  classical
  refine ⟨by simp_rw [fun i => (h i).value_at_origin], ?_, ?_⟩
  · exact HasDerivAt.fun_sum (fun i _ => (h i).y_axis)
  · let d (i : I) : ℝ → ℝ := (h i).x_derivative.choose
    have hd (i : I) : d i 0 = dx i := (h i).x_derivative.choose_spec.1
    refine ⟨fun y => ∑ i, d i y, by simp_rw [hd], ?_, ?_⟩
    · intro y
      exact HasDerivAt.fun_sum (fun i _ => (h i).x_derivative.choose_spec.2.1 y)
    · exact HasDerivAt.fun_sum (fun i _ => (h i).x_derivative.choose_spec.2.2)

end HasXYJet

variable {s p : ℕ}

/-- The state as a function of the two real perturbation parameters. -/
abbrev AnalyticState (s p : ℕ) := ℝ → ℝ → RowArray ℝ s p

/-- The coefficient table agrees with the state entry derivatives. -/
def HasXYStateJet (F : AnalyticState s p) (S : RestrictionState ℝ s p) : Prop :=
  ∀ i c, HasXYJet (fun x y => F x y i c) (S.constant i c) (S.x i c) (S.y i c) (S.mixed i c)

/-- The source step uses a normalized key curve with parameter `y`. -/
noncomputable def analyticSourceStep (β η : ℝ) (B : AuxMatrix ℝ s p) (F : AnalyticState s p)
    (j : Fin s) : AnalyticState s p :=
  fun x y i c => ∑ k, normalizedKeyTransition β η (Sum.inl j) (onAux (fun t => B t j)) y i k *
    F x y k c

/-- The readout step uses a normalized key curve with parameter `x`. -/
noncomputable def analyticReadoutStep (β η : ℝ) (A : QueryMatrix ℝ s p) (F : AnalyticState s p)
    (j : Fin s) : AnalyticState s p :=
  fun x y i c => ∑ k, normalizedKeyTransition β η (readoutRow j) (onAux (A j)) x i k * F x y k c

/-- The actual source key used by the recurrence has norm `η` at every `y`. -/
theorem analyticSourceKey_norm (η : ℝ) (hη : 0 ≤ η) (B : AuxMatrix ℝ s p)
    (j : Fin s) (y : ℝ) :
    ‖(WithLp.toLp 2 (normalizedKey η (Sum.inl j) (onAux (fun t => B t j)) y) :
      EuclideanSpace ℝ (RestrictionRow s p))‖ = η :=
  normalizedKey_norm η hη (Sum.inl j : RestrictionRow s p) (onAux (fun t => B t j)) rfl y

/-- The actual readout key used by the recurrence has norm `η` at every `x`. -/
theorem analyticReadoutKey_norm (η : ℝ) (hη : 0 ≤ η) (A : QueryMatrix ℝ s p)
    (i : Fin s) (x : ℝ) :
    ‖(WithLp.toLp 2 (normalizedKey η (readoutRow i) (onAux (A i)) x) :
      EuclideanSpace ℝ (RestrictionRow s p))‖ = η :=
  normalizedKey_norm η hη (readoutRow i : RestrictionRow s p) (onAux (A i)) rfl x

private noncomputable def transitionSlope (β η : ℝ) (r : RestrictionRow s p)
    (w : RestrictionRow s p → ℝ) (i k : RestrictionRow s p) : ℝ :=
  -(β * η ^ 2) * (coordinateVector r i * w k + w i * coordinateVector r k)

private theorem transition_value_sum (β η : ℝ) (r : RestrictionRow s p)
    (w : RestrictionRow s p → ℝ) (i : RestrictionRow s p) (c : Fin s) (M : RowArray ℝ s p) :
    (∑ k, normalizedKeyTransition β η r w 0 i k * M k c) = diagonalAction (β * η ^ 2) r M i c :=
  normalizedKeyTransition_state_zero β η r w (fun k => M k c) i

private theorem transition_slope_sum (β η : ℝ) (r : RestrictionRow s p)
    (w : RestrictionRow s p → ℝ) (i : RestrictionRow s p) (c : Fin s) (M : RowArray ℝ s p) :
    (∑ k, transitionSlope β η r w i k * M k c) = perturbationAction (β * η ^ 2) r w M i c := by
  have hsum : HasDerivAt (fun z => ∑ k, normalizedKeyTransition β η r w z i k * M k c)
      (∑ k, transitionSlope β η r w i k * M k c) 0 := by
    apply HasDerivAt.fun_sum
    intro k _
    exact (normalizedKeyTransition_hasDerivAt_zero β η r w i k).mul_const (M k c)
  exact hsum.unique (normalizedKeyTransition_state_hasDerivAt_zero β η r w (fun k => M k c) i)

/-- Propagate the mixed derivative table through a normalized source update. -/
theorem analyticSourceStep_preserves (β η : ℝ) (B : AuxMatrix ℝ s p) {F : AnalyticState s p}
    {S : RestrictionState ℝ s p} (h : HasXYStateJet F S) (j : Fin s) :
    HasXYStateJet (analyticSourceStep β η B F j) (sourceStep (β * η ^ 2) B S j) := by
  intro i c
  let r : RestrictionRow s p := Sum.inl j
  let w : RestrictionRow s p → ℝ := onAux (fun t => B t j)
  have ht (k : RestrictionRow s p) :
      HasXYJet (fun _ y => normalizedKeyTransition β η r w y i k)
        (normalizedKeyTransition β η r w 0 i k) 0 (transitionSlope β η r w i k) 0 :=
    HasXYJet.yCurve rfl (normalizedKeyTransition_hasDerivAt_zero β η r w i k)
  have hsum := HasXYJet.sum (fun k => (ht k).mul (h k c))
  simp only [zero_mul, zero_add] at hsum
  simp_rw [Finset.sum_add_distrib, transition_value_sum, transition_slope_sum] at hsum
  simpa [analyticSourceStep, sourceStep, r, w, Pi.add_apply, add_comm] using hsum

/-- Propagate the mixed derivative table through a normalized readout update. -/
theorem analyticReadoutStep_preserves (β η : ℝ) (A : QueryMatrix ℝ s p) {F : AnalyticState s p}
    {S : RestrictionState ℝ s p} (h : HasXYStateJet F S) (j : Fin s) :
    HasXYStateJet (analyticReadoutStep β η A F j) (readoutStep (β * η ^ 2) A S j) := by
  intro i c
  let r : RestrictionRow s p := readoutRow j
  let w : RestrictionRow s p → ℝ := onAux (A j)
  have ht (k : RestrictionRow s p) :
      HasXYJet (fun x _ => normalizedKeyTransition β η r w x i k)
        (normalizedKeyTransition β η r w 0 i k) (transitionSlope β η r w i k) 0 0 :=
    HasXYJet.xCurve rfl (normalizedKeyTransition_hasDerivAt_zero β η r w i k)
  have hsum := HasXYJet.sum (fun k => (ht k).mul (h k c))
  simp only [zero_mul, zero_add, add_zero] at hsum
  simp_rw [Finset.sum_add_distrib, transition_value_sum, transition_slope_sum] at hsum
  simpa [analyticReadoutStep, readoutStep, r, w, Pi.add_apply, add_comm] using hsum

private theorem fold_preserves (f : AnalyticState s p → Fin s → AnalyticState s p)
    (g : RestrictionState ℝ s p → Fin s → RestrictionState ℝ s p)
    (hstep : ∀ {F S}, HasXYStateJet F S → ∀ i, HasXYStateJet (f F i) (g S i))
    (xs : List (Fin s)) {F : AnalyticState s p} {S : RestrictionState ℝ s p}
    (h : HasXYStateJet F S) : HasXYStateJet (xs.foldl f F) (xs.foldl g S) := by
  induction xs generalizing F S with
  | nil => exact h
  | cons i xs ih => exact ih (hstep h i)

/-- All source steps in a round of the real recurrence. -/
noncomputable def analyticSourceRound (β η : ℝ) (B : AuxMatrix ℝ s p) (F : AnalyticState s p) :
    AnalyticState s p := (List.finRange s).foldl (analyticSourceStep β η B) F

/-- All readout steps in a round of the real recurrence. -/
noncomputable def analyticReadoutRound (β η : ℝ) (A : QueryMatrix ℝ s p) (F : AnalyticState s p) :
    AnalyticState s p := (List.finRange s).foldl (analyticReadoutStep β η A) F

/-- Run the normalized transition matrices from the one-hot loaded state. -/
noncomputable def runAnalyticRestriction (β η : ℝ) (A : ℕ → QueryMatrix ℝ s p)
    (B : ℕ → AuxMatrix ℝ s p) : ℕ → AnalyticState s p
  | 0 => fun _ _ => (roundState (β * η) 0 0).constant
  | u + 1 => analyticReadoutRound β η (A u)
      (analyticSourceRound β η (B u) (runAnalyticRestriction β η A B u))

/-- The executable coefficient recurrence computes the mixed derivatives of
the corresponding real states after every complete round. -/
theorem runAnalyticRestriction_hasXYStateJet (β η : ℝ) (A : ℕ → QueryMatrix ℝ s p)
    (B : ℕ → AuxMatrix ℝ s p) (u : ℕ) :
    HasXYStateJet (runAnalyticRestriction β η A B u) (runRestriction (β * η ^ 2) (β * η) A B u) := by
  induction u with
  | zero =>
      intro i c
      rcases i with i | (i | i) <;>
        exact HasXYJet.constantJet _
  | succ u ih =>
      rw [runAnalyticRestriction, runRestriction]
      exact fold_preserves _ _ (analyticReadoutStep_preserves β η (A u)) (List.finRange s)
        (fold_preserves _ _ (analyticSourceStep_preserves β η (B u)) (List.finRange s) ih)

/-- Read row `i` immediately after its own update within round `u+1`. -/
noncomputable def analyticReadout (β η : ℝ) (A : ℕ → QueryMatrix ℝ s p)
    (B : ℕ → AuxMatrix ℝ s p) (u : ℕ) (previous : List (Fin s)) (i c : Fin s)
    (x y : ℝ) : ℝ :=
  let initial := analyticSourceRound β η (B u) (runAnalyticRestriction β η A B u)
  let intermediate := previous.foldl (analyticReadoutStep β η (A u)) initial
  analyticReadoutStep β η (A u) intermediate i x y (readoutRow i) c

/-- The mixed derivative at a published readout position equals the
coefficient in the corresponding row after the complete round. -/
theorem analyticReadout_mixedPartial (β η : ℝ) (A : ℕ → QueryMatrix ℝ s p)
    (B : ℕ → AuxMatrix ℝ s p) (u : ℕ) (previous : List (Fin s)) (i c : Fin s)
    (hn : previous.Nodup) (hi : i ∉ previous) :
    mixedPartialAtOrigin (analyticReadout β η A B u previous i c) =
      (runRestriction (β * η ^ 2) (β * η) A B (u + 1)).mixed (readoutRow i) c := by
  let α := β * η ^ 2
  let g := β * η
  let initial := sourceRound α (B u) (runRestriction α g A B u)
  have hinit := fold_preserves _ _ (analyticSourceStep_preserves β η (B u)) (List.finRange s)
    (runAnalyticRestriction_hasXYStateJet β η A B u)
  have hpref := fold_preserves _ _ (analyticReadoutStep_preserves β η (A u)) previous hinit
  have hread := analyticReadoutStep_preserves β η (A u) hpref i (readoutRow i) c
  have heq : mixedPartialAtOrigin (analyticReadout β η A B u previous i c) =
      (readoutStep α (A u) (previous.foldl (readoutStep α (A u)) initial) i).mixed
        (readoutRow i) c := hread.mixedPartialAtOrigin_eq
  have hshape : initial = roundState ((1 - α) * (g * (1 - α) ^ u))
      (auxiliaryHistory α g B (u + 1)) (mixedHistory α g A B u) := by
    unfold initial
    rw [runRestriction_eq_roundState, sourceRound_roundState]
    rfl
  rw [heq, hshape, readoutStep_observed _ _ _ _ _ _ _ _ hn hi,
    runRestriction_eq_roundState]
  rfl

private theorem loadScale_ne_zero (β η : ℝ) (hα : β * η ^ 2 ≠ 0) : β * η ≠ 0 := by
  intro hg
  apply hα
  rw [pow_two, ← mul_assoc, hg, zero_mul]

/-- The hidden product in every round is recovered from the mixed partials
of the two consecutive real states at the readout row. -/
theorem analyticRestriction_recovers_independent_products (β η : ℝ)
    (hα : β * η ^ 2 ≠ 0) (hlambda : 1 - β * η ^ 2 ≠ 0)
    (A : ℕ → QueryMatrix ℝ s p) (H : ℕ → AuxMatrix ℝ s p)
    (hzero : H 0 = 0) (u : ℕ) (i c : Fin s) :
    let α := β * η ^ 2
    let B := encodeSources α (β * η) H
    let f (v : ℕ) (x y : ℝ) := runAnalyticRestriction β η A B v x y (readoutRow i) c
    ((1 - α) * mixedPartialAtOrigin (f u) - mixedPartialAtOrigin (f (u + 1))) / α =
      (A u * H (u + 1)) i c := by
  dsimp only
  rw [(runAnalyticRestriction_hasXYStateJet β η A _ u (readoutRow i) c).mixedPartialAtOrigin_eq,
    (runAnalyticRestriction_hasXYStateJet β η A _ (u + 1) (readoutRow i) c).mixedPartialAtOrigin_eq]
  exact recover_independent_products _ _ hα (loadScale_ne_zero β η hα) hlambda A H hzero u i c

/-- The first product is recovered from the first actual readout, since the
initial mixed coefficient before any round is zero. -/
theorem firstAnalyticReadout_recovers_product (β η : ℝ)
    (hα : β * η ^ 2 ≠ 0) (hlambda : 1 - β * η ^ 2 ≠ 0)
    (A : ℕ → QueryMatrix ℝ s p) (H : ℕ → AuxMatrix ℝ s p) (hzero : H 0 = 0)
    (previous : List (Fin s)) (i c : Fin s) (hn : previous.Nodup) (hi : i ∉ previous) :
    let α := β * η ^ 2
    let B := encodeSources α (β * η) H
    (-mixedPartialAtOrigin (analyticReadout β η A B 0 previous i c)) / α = (A 0 * H 1) i c := by
  dsimp only
  rw [analyticReadout_mixedPartial β η A _ 0 previous i c hn hi]
  have hrec := recover_independent_products (β * η ^ 2) (β * η) hα
    (loadScale_ne_zero β η hα) hlambda A H hzero 0 i c
  have hstart : (runRestriction (β * η ^ 2) (β * η) A
      (encodeSources (β * η ^ 2) (β * η) H) 0).mixed (readoutRow i) c = 0 := rfl
  simpa [hstart] using hrec

/-- Every later product is a fixed linear combination of the mixed
derivatives at two consecutive actual readout steps. -/
theorem consecutiveAnalyticReadouts_recover_product (β η : ℝ)
    (hα : β * η ^ 2 ≠ 0) (hlambda : 1 - β * η ^ 2 ≠ 0)
    (A : ℕ → QueryMatrix ℝ s p) (H : ℕ → AuxMatrix ℝ s p) (hzero : H 0 = 0)
    (u : ℕ) (beforeFirst beforeSecond : List (Fin s)) (i c : Fin s)
    (hnFirst : beforeFirst.Nodup) (hiFirst : i ∉ beforeFirst)
    (hnSecond : beforeSecond.Nodup) (hiSecond : i ∉ beforeSecond) :
    let α := β * η ^ 2
    let B := encodeSources α (β * η) H
    ((1 - α) * mixedPartialAtOrigin (analyticReadout β η A B u beforeFirst i c) -
      mixedPartialAtOrigin (analyticReadout β η A B (u + 1) beforeSecond i c)) / α =
      (A (u + 1) * H (u + 2)) i c := by
  dsimp only
  rw [analyticReadout_mixedPartial β η A _ u beforeFirst i c hnFirst hiFirst,
    analyticReadout_mixedPartial β η A _ (u + 1) beforeSecond i c hnSecond hiSecond]
  exact recover_independent_products _ _ hα (loadScale_ne_zero β η hα) hlambda A H hzero (u + 1) i c

private def readoutPrefix (i : Fin s) : List (Fin s) := (List.finRange s).take i.val

private theorem readoutPrefix_nodup (i : Fin s) : (readoutPrefix i).Nodup :=
  (List.take_sublist i.val (List.finRange s)).nodup (List.nodup_finRange s)

private theorem readoutPrefix_not_mem (i : Fin s) : i ∉ readoutPrefix i := by
  intro hi
  have hlt := (List.mem_take_iff_idxOf_lt (List.mem_finRange i)).mp hi
  simp at hlt

/-- The actual readout in the specified increasing row order. -/
noncomputable def analyticReadoutInOrder (β η : ℝ) (A : ℕ → QueryMatrix ℝ s p)
    (B : ℕ → AuxMatrix ℝ s p) (u : ℕ) (i c : Fin s) : ℝ → ℝ → ℝ :=
  analyticReadout β η A B u (readoutPrefix i) i c

/-- Each independent product is determined by the actual in-order readout
functions. The preceding mixed coefficient is zero before the first round. -/
theorem analyticReadoutInOrder_recovers_product (β η : ℝ)
    (hα : β * η ^ 2 ≠ 0) (hlambda : 1 - β * η ^ 2 ≠ 0)
    (A : ℕ → QueryMatrix ℝ s p) (H : ℕ → AuxMatrix ℝ s p) (hzero : H 0 = 0)
    (u : ℕ) (i c : Fin s) :
    let α := β * η ^ 2
    let B := encodeSources α (β * η) H
    let previous := match u with
      | 0 => 0
      | v + 1 => mixedPartialAtOrigin (analyticReadoutInOrder β η A B v i c)
    ((1 - α) * previous - mixedPartialAtOrigin (analyticReadoutInOrder β η A B u i c)) / α =
      (A u * H (u + 1)) i c := by
  cases u with
  | zero =>
      simpa [analyticReadoutInOrder] using
        firstAnalyticReadout_recovers_product β η hα hlambda A H hzero (readoutPrefix i)
          i c (readoutPrefix_nodup i) (readoutPrefix_not_mem i)
  | succ v =>
      exact consecutiveAnalyticReadouts_recover_product β η hα hlambda A H hzero v
        (readoutPrefix i) (readoutPrefix i) i c (readoutPrefix_nodup i) (readoutPrefix_not_mem i)
        (readoutPrefix_nodup i) (readoutPrefix_not_mem i)

end MatrixComplexity.DeltaRule
