import MatrixComplexityLean.DeltaAnalyticBridge
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.Ring

/-!
# Finite bilinear reduction for the delta-rule restriction

For a finite number of rounds, source reparameterization and readout
differencing are linear maps. Consequently a common bilinear algorithm for
the mixed readouts yields an algorithm of the same rank for an independent
batch of rectangular matrix products. The left factors of the latter
algorithm must separate all left input matrices.
-/

namespace MatrixComplexity.DeltaRule

open scoped BigOperators

variable {h s p : ℕ}

abbrev QueryBatch (h s p : ℕ) := Fin h → QueryMatrix ℝ s p
abbrev AuxBatch (h s p : ℕ) := Fin h → AuxMatrix ℝ s p
abbrev ReadBatch (h s : ℕ) := Fin h → ReadMatrix ℝ s

/-- Extend a finite schedule by zeros after its last round. -/
def extendRounds {E : Type*} [AddCommMonoid E] [Module ℝ E] :
    (Fin h → E) →ₗ[ℝ] (ℕ → E) where
  toFun A u := if hu : u < h then A ⟨u, hu⟩ else 0
  map_add' := by
    intro A B
    funext u
    by_cases hu : u < h <;> simp [hu]
  map_smul' := by
    intro a A
    funext u
    by_cases hu : u < h <;> simp [hu]

@[simp] theorem extendRounds_apply_lt {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Fin h → E) (u : ℕ) (hu : u < h) : extendRounds A u = A ⟨u, hu⟩ := by
  simp [extendRounds, hu]

private def truncateRounds {E : Type*} [AddCommMonoid E] [Module ℝ E] :
    (ℕ → E) →ₗ[ℝ] (Fin h → E) where
  toFun A u := A u.val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- Index the auxiliary states starting with a zero state before round one. -/
def extendAuxiliaryHistory : AuxBatch h s p →ₗ[ℝ] (ℕ → AuxMatrix ℝ s p) where
  toFun H u := match u with
    | 0 => 0
    | v + 1 => extendRounds H v
  map_add' := by
    intro H J
    funext u
    cases u with
    | zero => simp
    | succ u => exact congrFun (map_add extendRounds H J) u
  map_smul' := by
    intro a H
    funext u
    cases u with
    | zero => simp
    | succ u => exact congrFun (map_smul extendRounds a H) u

/-- Translate the desired finite right input into source perturbations. -/
noncomputable def finiteEncodeSources (β η : ℝ) : AuxBatch h s p →ₗ[ℝ] AuxBatch h s p :=
  truncateRounds.comp ((encodeSourcesLinear (β * η ^ 2) (β * η)).comp extendAuxiliaryHistory)

private theorem runAnalyticRestriction_congr_through (β η : ℝ)
    {A A' : ℕ → QueryMatrix ℝ s p} {B B' : ℕ → AuxMatrix ℝ s p} (u : ℕ)
    (hA : ∀ v < u, A v = A' v) (hB : ∀ v < u, B v = B' v) :
    runAnalyticRestriction β η A B u = runAnalyticRestriction β η A' B' u := by
  induction u with
  | zero => rfl
  | succ u ih =>
      rw [runAnalyticRestriction, runAnalyticRestriction, hA u (Nat.lt_succ_self _),
        hB u (Nat.lt_succ_self _), ih (fun v hv => hA v (Nat.lt_succ_of_lt hv))
          (fun v hv => hB v (Nat.lt_succ_of_lt hv))]

private theorem analyticReadoutInOrder_congr_through (β η : ℝ)
    {A A' : ℕ → QueryMatrix ℝ s p} {B B' : ℕ → AuxMatrix ℝ s p} (u : ℕ) (i c : Fin s)
    (hA : ∀ v ≤ u, A v = A' v) (hB : ∀ v ≤ u, B v = B' v) :
    analyticReadoutInOrder β η A B u i c = analyticReadoutInOrder β η A' B' u i c := by
  unfold analyticReadoutInOrder analyticReadout
  rw [hA u le_rfl, hB u le_rfl, runAnalyticRestriction_congr_through β η u
    (fun v hv => hA v hv.le) (fun v hv => hB v hv.le)]

/-- The finite family of actual mixed readouts, before right reparameterization. -/
noncomputable def finiteMixedReadouts (β η : ℝ) (A : QueryBatch h s p) (B : AuxBatch h s p) :
    ReadBatch h s := fun u i c =>
  mixedPartialAtOrigin (analyticReadoutInOrder β η (extendRounds A) (extendRounds B) u.val i c)

/-- The independent rectangular matrix products in the reduction. -/
def batchProducts (A : QueryBatch h s p) (H : AuxBatch h s p) : ReadBatch h s :=
  fun u => A u * H u

private def previousRead (T : ReadBatch h s) (u : Fin h) (i c : Fin s) : ℝ :=
  if 0 < u.val then T ⟨u.val - 1, (Nat.sub_le _ _).trans_lt u.isLt⟩ i c else 0

/-- Extract each product via an output-side linear map. -/
noncomputable def recoverReadoutsLinear (α : ℝ) : ReadBatch h s →ₗ[ℝ] ReadBatch h s where
  toFun T u i c := ((1 - α) * previousRead T u i c - T u i c) / α
  map_add' := by
    intro T V
    funext u i c
    change ((1 - α) * previousRead (T + V) u i c - (T + V) u i c) / α =
      ((1 - α) * previousRead T u i c - T u i c) / α +
        ((1 - α) * previousRead V u i c - V u i c) / α
    by_cases hu : 0 < u.val <;> simp [previousRead, hu] <;> ring
  map_smul' := by
    intro a T
    funext u i c
    change ((1 - α) * previousRead (a • T) u i c - (a • T) u i c) / α =
      a * (((1 - α) * previousRead T u i c - T u i c) / α)
    by_cases hu : 0 < u.val <;> simp [previousRead, hu] <;> ring

private theorem finiteMixedReadouts_with_encoded_sources (β η : ℝ) (A : QueryBatch h s p)
    (H : AuxBatch h s p) (u : Fin h) (i c : Fin s) :
    finiteMixedReadouts β η A (finiteEncodeSources β η H) u i c =
      mixedPartialAtOrigin (analyticReadoutInOrder β η (extendRounds A)
        (encodeSources (β * η ^ 2) (β * η) (extendAuxiliaryHistory H)) u.val i c) := by
  unfold finiteMixedReadouts
  congr 1
  apply analyticReadoutInOrder_congr_through
  · intro v _
    rfl
  · intro v hv
    have hvh : v < h := lt_of_le_of_lt hv u.isLt
    rw [extendRounds_apply_lt _ _ hvh]
    rfl

/-- The finite sequence restriction is a bilinear reduction with a linear
input substitution on the right and a linear map on the outputs. -/
theorem finiteReadouts_recover_batchProducts (β η : ℝ) (hα : β * η ^ 2 ≠ 0)
    (hlambda : 1 - β * η ^ 2 ≠ 0) (A : QueryBatch h s p) (H : AuxBatch h s p) :
    recoverReadoutsLinear (β * η ^ 2) (finiteMixedReadouts β η A (finiteEncodeSources β η H)) =
      batchProducts A H := by
  funext u i c
  let α := β * η ^ 2
  let T := finiteMixedReadouts β η A (finiteEncodeSources β η H)
  change ((1 - α) * previousRead T u i c - T u i c) / α = (A u * H u) i c
  rcases u with ⟨u, hu⟩
  have hmain := analyticReadoutInOrder_recovers_product β η hα hlambda (extendRounds A)
    (extendAuxiliaryHistory H) (by rfl) u i c
  have hHistory : extendAuxiliaryHistory H (u + 1) = H ⟨u, hu⟩ :=
    extendRounds_apply_lt H u hu
  dsimp only at hmain
  rw [extendRounds_apply_lt A u hu, hHistory] at hmain
  change ((1 - α) * previousRead T ⟨u, hu⟩ i c -
    finiteMixedReadouts β η A (finiteEncodeSources β η H) ⟨u, hu⟩ i c) / α = _
  rw [finiteMixedReadouts_with_encoded_sources]
  cases u with
  | zero => simpa [previousRead, α] using hmain
  | succ u =>
      have huv : u < h := (Nat.lt_succ_self u).trans hu
      have hprev : previousRead T ⟨u + 1, hu⟩ i c = T ⟨u, huv⟩ i c := by
        simp [previousRead]
      rw [hprev]
      dsimp only [T]
      rw [finiteMixedReadouts_with_encoded_sources]
      exact hmain

/-- A shared list of products of linear forms for a batched map. -/
structure SharedProducts (r : ℕ) (F : QueryBatch h s p → AuxBatch h s p → ReadBatch h s) where
  left : Fin r → QueryBatch h s p →ₗ[ℝ] ℝ
  right : Fin r → AuxBatch h s p →ₗ[ℝ] ℝ
  out : Fin r → ReadBatch h s
  computes : ∀ A B, F A B = ∑ t, (left t A * right t B) • out t

/-- The readout reduction preserves the number of shared rank-one products. -/
noncomputable def sharedProducts_batchProducts_of_readouts (β η : ℝ) (hα : β * η ^ 2 ≠ 0)
    (hlambda : 1 - β * η ^ 2 ≠ 0) {r : ℕ}
    (D : SharedProducts r (finiteMixedReadouts (h := h) (s := s) (p := p) β η)) :
    SharedProducts r (batchProducts (h := h) (s := s) (p := p)) where
  left := D.left
  right t := (D.right t).comp (finiteEncodeSources β η)
  out t := recoverReadoutsLinear (β * η ^ 2) (D.out t)
  computes := by
    intro A H
    rw [← finiteReadouts_recover_batchProducts β η hα hlambda A H, D.computes, map_sum]
    simp

private theorem leftFactors_injective {r : ℕ} (hs : 0 < s)
    (D : SharedProducts r (batchProducts (h := h) (s := s) (p := p))) :
    Function.Injective (fun (A : QueryBatch h s p) (t : Fin r) => D.left t A) := by
  intro A A' hleft
  funext u i k
  let H : AuxBatch h s p := fun _ l _ => if l = k then 1 else 0
  let c : Fin s := ⟨0, hs⟩
  have hOut : batchProducts A H = batchProducts A' H := by
    rw [D.computes, D.computes]
    apply Finset.sum_congr rfl
    intro t _
    have ht : D.left t A = D.left t A' := congrFun hleft t
    rw [ht]
  have hCoordinate (Q : QueryBatch h s p) : batchProducts Q H u i c = Q u i k := by
    change (∑ l : Fin p, Q u i l * (if l = k then 1 else 0)) = Q u i k
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl
      simp [hl]
    · simp
  have heq := congrFun (congrFun (congrFun hOut u) i) c
  rw [hCoordinate, hCoordinate] at heq
  exact heq

/-- An elementary rank lower bound for a shared algorithm for the product batch. -/
theorem batchProducts_sharedProducts_lowerBound {r : ℕ} (hs : 0 < s)
    (D : SharedProducts r (batchProducts (h := h) (s := s) (p := p))) : h * s * p ≤ r := by
  let L : QueryBatch h s p →ₗ[ℝ] (Fin r → ℝ) := LinearMap.pi D.left
  have hinj : Function.Injective L := leftFactors_injective hs D
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  have hleft : Module.finrank ℝ (QueryBatch h s p) = h * s * p := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_matrix, Nat.mul_assoc]
  rw [hleft, Module.finrank_fin_fun] at hdim
  exact hdim

/-- Any shared bilinear algorithm producing the mixed readouts has at least
as many products as the dimension of the independent left input family. -/
theorem mixedReadout_sharedProducts_lowerBound (β η : ℝ) (hα : β * η ^ 2 ≠ 0)
    (hlambda : 1 - β * η ^ 2 ≠ 0) {r : ℕ} (hs : 0 < s)
    (D : SharedProducts r (finiteMixedReadouts (h := h) (s := s) (p := p) β η)) : h * s * p ≤ r :=
  batchProducts_sharedProducts_lowerBound hs (sharedProducts_batchProducts_of_readouts β η hα hlambda D)

end MatrixComplexity.DeltaRule
