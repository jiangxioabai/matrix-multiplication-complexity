import MatrixComplexityLean.AlgebraicBorderRank
import MatrixComplexityLean.DeltaBlockBatching
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Score projections after eliminating stored slots

The mixed score relations may contain arbitrary contributions from the
stored scalars. Taking combinations in the left kernel of their coefficient
matrix removes those contributions without changing the rank terms of the
remaining bilinear form.
-/

namespace MatrixComplexity.MemoryRecomputationAttention

open BilinearAlgorithms DeltaRule
open scoped BigOperators

/-- Score coordinates in the last-key-zero specialization have no nonzero
constant linear relation. Each coefficient is isolated by two matrix units. -/
theorem scoreCoordinates_independent_mod_constants {N d m : ℕ} (hd : 0 < d)
    (coefficient : Fin N × Fin m → ℝ) (constant : ℝ)
    (h : ∀ (X : Matrix (Fin N) (Fin d) ℝ) (Y : Matrix (Fin d) (Fin m) ℝ),
      (∑ o, coefficient o * (X * Y) o.1 o.2) = constant) :
    constant = 0 ∧ coefficient = 0 := by
  have hZero : constant = 0 := by simpa using (h 0 0).symm
  refine ⟨hZero, ?_⟩
  funext o
  let k : Fin d := ⟨0, hd⟩
  have hSingle : Matrix.single o.1 k (1 : ℝ) * Matrix.single k o.2 (1:ℝ) =
      Matrix.single o.1 o.2 (1:ℝ) := by rw [Matrix.single_mul_single_same, one_mul]
  have hEntry (p : Fin N × Fin m) : Matrix.single o.1 o.2 (1 : ℝ) p.1 p.2 =
      if o = p then 1 else 0 := by
    simp only [Matrix.single_apply, Prod.ext_iff]
  have hCoeff := h (Matrix.single o.1 k 1) (Matrix.single k o.2 1)
  rw [hSingle, hZero] at hCoeff
  simp only [hEntry, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hCoeff
  exact hCoeff

/-- The coefficient tensor of the measurements in a subspace of output
linear functionals, represented by row vectors in the output coordinates. -/
def projectedCoefficients {X Y O : Type*} [Fintype O]
    (T : X → Y → O → ℝ) (W : Submodule ℝ (O → ℝ)) (x : X) (y : Y) (w : W) : ℝ :=
  ∑ o, w.val o * T x y o

private theorem weightedResidual_factors {X Y J R : Type*} [Fintype J] [Fintype R]
    {T : X → Y → J → ℝ} (decomposition : CoefficientDecomposition T R)
    (x : X) (y : Y) (c : J → ℝ) :
    (∑ j, c j * T x y j) = ∑ t, decomposition.left t x * decomposition.right t y *
      (∑ j, c j * decomposition.output t j) := by
  calc
    _ = ∑ j, ∑ t, decomposition.left t x * decomposition.right t y *
        (c j * decomposition.output t j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [decomposition.computes, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = ∑ t, ∑ j, decomposition.left t x * decomposition.right t y *
        (c j * decomposition.output t j) := Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

/-- The algebraic step of Section 3.3. The rows of `L` describe the score
relations and are independent. The image dimension of `G` measures how
many of those row directions use stored slots. The joint charge bounds
that dimension plus the number of absent score relations. -/
theorem exists_projection_after_storage_elimination {X Y O R : Type*} [Fintype O] [Fintype R]
    {ℓ q : ℕ} (T : X → Y → O → ℝ) (L : (Fin ℓ → ℝ) →ₗ[ℝ] (O → ℝ))
    (G : (Fin ℓ → ℝ) →ₗ[ℝ] (Fin q → ℝ)) (stored : X → Y → Fin q → ℝ)
    {residual : X → Y → Fin ℓ → ℝ} (decomposition : CoefficientDecomposition residual R)
    (hL : Function.Injective L)
    (hRelation : ∀ x y c, (∑ o, L c o * T x y o) =
      (∑ j, c j * residual x y j) + ∑ k, G c k * stored x y k)
    (hJointCharge : Fintype.card O - ℓ + Module.finrank ℝ (LinearMap.range G) ≤ q) :
    ∃ W : Submodule ℝ (O → ℝ), Fintype.card O - q ≤ Module.finrank ℝ W ∧
      Nonempty (CoefficientDecomposition (projectedCoefficients T W) R) := by
  classical
  let weightMap : (LinearMap.ker G) →ₗ[ℝ] (O → ℝ) := L.comp (LinearMap.ker G).subtype
  have hWeightMap : Function.Injective weightMap := hL.comp Subtype.val_injective
  let W := LinearMap.range weightMap
  let e : LinearMap.ker G ≃ₗ[ℝ] W := LinearEquiv.ofInjective weightMap hWeightMap
  have hAvailable : ℓ ≤ Fintype.card O := by
    simpa only [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      (LinearMap.finrank_le_finrank_of_injective hL)
  have hRankNullity := G.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun, e.finrank_eq] at hRankNullity
  refine ⟨W, by omega, ⟨{
    left := decomposition.left
    right := decomposition.right
    output := fun t w => ∑ j, (e.symm w).val j * decomposition.output t j
    computes := ?_ }⟩⟩
  intro x y w
  have hWeight : L (e.symm w).val = w.val := by
    change weightMap (e.symm w) = w.val
    exact LinearEquiv.ofInjective_symm_apply weightMap w
  have hSlot : G (e.symm w).val = 0 := LinearMap.mem_ker.mp (e.symm w).prop
  unfold projectedCoefficients
  rw [← hWeight, hRelation]
  simp only [hSlot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact weightedResidual_factors decomposition x y (e.symm w).val

noncomputable def projection_decomposition_on_basis {X Y O R J : Type*} [Fintype O] [Fintype R]
    {T : X → Y → O → ℝ} {W : Submodule ℝ (O → ℝ)}
    (basis : Module.Basis J ℝ W) (decomposition : CoefficientDecomposition (projectedCoefficients T W) R) :
    CoefficientDecomposition (fun x y j => projectedCoefficients T W x y (basis j)) R :=
  decomposition.pullback id id (fun j => basis j)

/-- The resulting measurements for the paper's rectangular score product.
The same `2*s` rank terms are retained after slot elimination. -/
theorem rectangularProjection_after_storage_elimination {N d ℓ q s : ℕ}
    (L : (Fin ℓ → ℝ) →ₗ[ℝ] (Fin N × Fin (N - 1) → ℝ))
    (G : (Fin ℓ → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (stored : (Fin N × Fin d) → (Fin d × Fin (N - 1)) → Fin q → ℝ)
    {residual : (Fin N × Fin d) → (Fin d × Fin (N - 1)) → Fin ℓ → ℝ}
    (decomposition : CoefficientDecomposition residual (Fin (2 * s)))
    (hL : Function.Injective L)
    (hRelation : ∀ x y c, (∑ o, L c o * rectangularCoefficients x y o) =
      (∑ j, c j * residual x y j) + ∑ k, G c k * stored x y k)
    (hJointCharge : N * (N - 1) - ℓ + Module.finrank ℝ (LinearMap.range G) ≤ q) :
    ∃ W : Submodule ℝ (Fin N × Fin (N - 1) → ℝ), N * (N - 1) - q ≤ Module.finrank ℝ W ∧
      Nonempty (CoefficientDecomposition
        (projectedCoefficients (rectangularCoefficients (I := Fin N) (J := Fin d) (K := Fin (N - 1))) W)
        (Fin (2 * s))) := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    (exists_projection_after_storage_elimination rectangularCoefficients L G stored decomposition hL hRelation
      (by simpa only [Fintype.card_prod, Fintype.card_fin] using hJointCharge))

/-- Choose exactly `N*(N-1)-q` independent measurements from a certified
projection. Its finite coefficient tensor has the same rank upper bound. -/
theorem exists_rectangularProjection_rank_profile {N d q s : ℕ}
    (W : Submodule ℝ (Fin N × Fin (N - 1) → ℝ))
    (hDimension : N * (N - 1) - q ≤ Module.finrank ℝ W)
    (decomposition : CoefficientDecomposition
      (projectedCoefficients (rectangularCoefficients (I := Fin N) (J := Fin d) (K := Fin (N - 1))) W)
      (Fin (2 * s))) :
    ∃ rows : Fin (N * (N - 1) - q) → (Fin N × Fin (N - 1) → ℝ),
      LinearIndependent ℝ rows ∧
      CoefficientRankAtMost (fun e : (Fin N × Fin d) ×
        ((Fin d × Fin (N - 1)) × Fin (N * (N - 1) - q)) =>
        ∑ o, rows e.2.2 o * rectangularCoefficients e.1 e.2.1 o) (2 * s) := by
  let basis := Module.finBasis ℝ W
  let selected := Fin.castLEEmb hDimension
  let rows (i : Fin (N * (N - 1) - q)) : Fin N × Fin (N - 1) → ℝ := (basis (selected i)).val
  have hKernel : LinearMap.ker W.subtype = ⊥ := LinearMap.ker_eq_bot.mpr Subtype.val_injective
  have hRows : LinearIndependent ℝ rows :=
    (basis.linearIndependent.comp selected selected.injective).map' W.subtype hKernel
  refine ⟨rows, hRows, Fin (2 * s), Finset.univ, decomposition.left, decomposition.right,
    fun t i => decomposition.output t (basis (selected i)), by simp, ?_⟩
  rintro ⟨x, y, i⟩
  exact decomposition.computes x y (basis (selected i))

/-- When there is a nonempty inner axis, the projected multiplication tensor
needs at least as many rank terms as there are independent measurements. -/
theorem rectangularProjection_finrank_le_terms {N d m : ℕ} {R : Type*} [Fintype R] (hd : 0 < d)
    (W : Submodule ℝ (Fin N × Fin m → ℝ))
    (decomposition : CoefficientDecomposition
      (projectedCoefficients (rectangularCoefficients (I := Fin N) (J := Fin d) (K := Fin m)) W) R) :
    Module.finrank ℝ W ≤ Fintype.card R := by
  classical
  let k : Fin d := ⟨0, hd⟩
  let factors (t : R) (o : Fin N × Fin m) := decomposition.left t (o.1, k) * decomposition.right t (k, o.2)
  have hUnit (o p : Fin N × Fin m) : rectangularCoefficients (o.1, k) (k, o.2) p =
      if o = p then 1 else 0 := by simp [rectangularCoefficients, Prod.ext_iff]
  have hExpand (w : W) : w.val = ∑ t, decomposition.output t w • factors t := by
    funext o
    have h := decomposition.computes (o.1, k) (k, o.2) w
    simp only [projectedCoefficients, hUnit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h
    rw [h]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, factors]
    apply Finset.sum_congr rfl
    intro t _
    ring
  let span := Submodule.span ℝ (Set.range factors)
  have hSub : W ≤ span := by
    intro w hw
    have h := hExpand (⟨w, hw⟩ : W)
    change w = _ at h
    rw [h]
    exact Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩))
  exact (Submodule.finrank_mono hSub).trans (finrank_range_le_card factors)

theorem rectangularProjection_work_floor {N d q s : ℕ} (hd : 0 < d)
    (W : Submodule ℝ (Fin N × Fin (N - 1) → ℝ))
    (hDimension : N * (N - 1) - q ≤ Module.finrank ℝ W)
    (decomposition : CoefficientDecomposition
      (projectedCoefficients (rectangularCoefficients (I := Fin N) (J := Fin d) (K := Fin (N - 1))) W)
      (Fin (2 * s))) :
    N * (N - 1) - q ≤ 2 * s :=
  hDimension.trans (by simpa only [Fintype.card_fin] using rectangularProjection_finrank_le_terms hd W decomposition)

/-- The joint slot bound gives a finite projection with the advertised
number of independent measurements and the original `2*s` rank bound. -/
theorem rectangularProjection_rank_profile_of_jointCharge {N d ℓ q s : ℕ} (hd : 0 < d)
    (L : (Fin ℓ → ℝ) →ₗ[ℝ] (Fin N × Fin (N - 1) → ℝ))
    (G : (Fin ℓ → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (stored : (Fin N × Fin d) → (Fin d × Fin (N - 1)) → Fin q → ℝ)
    {residual : (Fin N × Fin d) → (Fin d × Fin (N - 1)) → Fin ℓ → ℝ}
    (decomposition : CoefficientDecomposition residual (Fin (2 * s)))
    (hL : Function.Injective L)
    (hRelation : ∀ x y c, (∑ o, L c o * rectangularCoefficients x y o) =
      (∑ j, c j * residual x y j) + ∑ k, G c k * stored x y k)
    (hJointCharge : N * (N - 1) - ℓ + Module.finrank ℝ (LinearMap.range G) ≤ q) :
    N * (N - 1) - q ≤ 2 * s ∧
      ∃ rows : Fin (N * (N - 1) - q) → (Fin N × Fin (N - 1) → ℝ),
        LinearIndependent ℝ rows ∧
        CoefficientRankAtMost (fun e : (Fin N × Fin d) ×
          ((Fin d × Fin (N - 1)) × Fin (N * (N - 1) - q)) =>
          ∑ o, rows e.2.2 o * rectangularCoefficients e.1 e.2.1 o) (2 * s) := by
  obtain ⟨W, hDimension, ⟨projected⟩⟩ :=
    rectangularProjection_after_storage_elimination L G stored decomposition hL hRelation hJointCharge
  exact ⟨rectangularProjection_work_floor hd W hDimension projected,
    exists_rectangularProjection_rank_profile W hDimension projected⟩

end MatrixComplexity.MemoryRecomputationAttention
