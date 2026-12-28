import MatrixComplexityLean.PreprocessedSmoothLift
import Mathlib.Data.Matrix.Basis

/-! Lifting a fixed score projection to a rectangular matrix product. -/

namespace MatrixComplexity.PreprocessedAttention

open MatrixProductVerification.AnalyticRank BilinearAlgorithms DeltaRule Filter
open scoped Topology

private theorem singleProduct_coeff {B D N : Type*} [Fintype D]
    [DecidableEq B] [DecidableEq D] [DecidableEq N]
    (i : B × D) (j : D × N) (o : B × N) :
    (Matrix.single i.1 i.2 (1 : ℝ) * Matrix.single j.1 j.2 (1 : ℝ)) o.1 o.2 = rectangularCoefficients i j o := by
  rcases i with ⟨i, k⟩
  rcases j with ⟨k', j⟩
  by_cases h : k = k'
  · subst k'
    rw [Matrix.single_mul_single_same]
    simp [rectangularCoefficients, Matrix.single, and_comm, and_left_comm]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h (1:ℝ)]
    simp [rectangularCoefficients, h]

/-- The reference term may vary arbitrarily with the cache parameter. -/
theorem rectangularScoreProjection_rank {b d n s : ℕ} {C H : Type*} [Fintype H]
    (P : Program ((Fin b × Fin d) ⊕ C) s) (ports : H → Fin s)
    (weight : (Fin b × Fin n) → H → ℝ) (Q : Matrix (Fin b) (Fin d) ℝ)
    (K : Matrix (Fin d) (Fin n) ℝ) (c : C → ℝ)
    (cache : (Fin d × Fin n) → ℝ → C → ℝ)
    (cacheDeriv : (Fin d × Fin n) → C → ℝ)
    (hzero : ∀ j p, cache j 0 p = c p)
    (hcache : ∀ j p, HasDerivAt (fun t => cache j t p) (cacheDeriv j p) 0)
    (hreg : P.StandardRegularAt (Sum.elim (fun p => Q p.1 p.2) c))
    (reference : (Fin d × Fin n) → ℝ → (Fin b × Fin n) → ℝ)
    (hproject : ∀ (i : Fin b × Fin d) (j : Fin d × Fin n) (o : Fin b × Fin n),
      (fun u : ℝ × ℝ => ∑ h, weight o h * P.eval
        (Sum.elim (fun p => (Q + u.1 • Matrix.single i.1 i.2 (1:ℝ)) p.1 p.2) (cache j u.2)) (ports h))
        =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] (fun u =>
          ((Q + u.1 • Matrix.single i.1 i.2 (1:ℝ)) * (K + u.2 • Matrix.single j.1 j.2 (1:ℝ))) o.1 o.2 +
            reference j u.2 o)) :
    CoefficientRankAtMost (coefficientTensor (matrixProductPairing (K := ℝ) (m := b) (n := d) (p := n)))
      (2 * P.nonlinearCount) := by
  let leftUnit (i : Fin b × Fin d) : Matrix (Fin b) (Fin d) ℝ := Matrix.single i.1 i.2 1
  let rightUnit (j : Fin d × Fin n) : Matrix (Fin d) (Fin n) ℝ := Matrix.single j.1 j.2 1
  let base := Sum.elim (fun p : Fin b × Fin d => Q p.1 p.2) c
  let left := fun (x : (Fin b × Fin d) ⊕ C) (i : Fin b × Fin d) => Sum.elim (fun p : Fin b × Fin d => leftUnit i p.1 p.2) 0 x
  let right := fun (x : (Fin b × Fin d) ⊕ C) (j : Fin d × Fin n) => Sum.elim (0 : Fin b × Fin d → ℝ) (cacheDeriv j) x
  let curve := fun i j (u t : ℝ) => Sum.elim (fun p : Fin b × Fin d => (Q + u • leftUnit i) p.1 p.2) (cache j t)
  let E := (Fin b × Fin d) × ((Fin d × Fin n) × (Fin b × Fin n))
  let offset (e : E) (t : ℝ) :=
    (Q * (K + t • rightUnit e.2.1)) e.2.2.1 e.2.2.2 + reference e.2.1 t e.2.2
  let slope (e : E) := (leftUnit e.1 * K) e.2.2.1 e.2.2.2
  let target (e : E) := rectangularCoefficients e.1 e.2.1 e.2.2
  have hinput (i j x) : SliceJet (fun u t => curve i j u t x) (base x) (left x i) (right x j) 0 := by
    simpa only [curve, base, left, right, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      query_cache_sliceJet (fun p => Q p.1 p.2) (fun p => leftUnit i p.1 p.2) c (cacheDeriv j)
        (cache j) (hzero j) (hcache j) x
  have hformula (e : E) : (fun p : ℝ × ℝ => ∑ h, weight e.2.2 h *
      P.eval (curve e.1 e.2.1 p.1 p.2) (ports h)) =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))]
      (fun p => offset e p.2 + p.1 * (slope e + p.2 * target e)) := by
    refine (hproject e.1 e.2.1 e.2.2).mono (fun u hu => hu.trans ?_)
    change ((Q + u.1 • leftUnit e.1) * (K + u.2 • rightUnit e.2.1)) e.2.2.1 e.2.2.2 +
      reference e.2.1 u.2 e.2.2 = _
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add (leftUnit e.1), Matrix.mul_smul]
    simp only [offset, slope, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show (leftUnit e.1 * rightUnit e.2.1) e.2.2.1 e.2.2.2 = target e from
      singleProduct_coeff e.1 e.2.1 e.2.2]
    ring
  have hR := projected_program_mixed_rank P base left right ports weight curve hreg
    hinput offset slope target hformula
  have hEq : coefficientTensor (matrixProductPairing (K := ℝ) (m := b) (n := d) (p := n)) = target := by
    funext e
    change matrixProductPairing (matrixUnit (K := ℝ) e.1.1 e.1.2) (matrixUnit e.2.1.1 e.2.1.2)
      (matrixUnit e.2.2.1 e.2.2.2) = _
    rw [matrixProductPairing_matrixUnit] <;> rfl
  rw [hEq]
  exact hR

end MatrixComplexity.PreprocessedAttention
