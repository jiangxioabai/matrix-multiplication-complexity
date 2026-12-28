import MatrixComplexityLean.PolynomialAttentionInputs
import MatrixComplexityLean.PreprocessedSmoothLift
import MatrixComplexityLean.PreprocessedGateLift
import MatrixComplexityLean.CircuitLocalRank
import MatrixComplexityLean.WeightedProductRanks

/-! # The mixed tensor of globally projected score differences -/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler PreprocessedAttention BilinearAlgorithms DeltaRule
open scoped Topology Matrix

variable {n d s : ℕ}

private def queryD (x : Inputs (n+1) d) (i : Rows (n+1) d) : ℝ :=
  match x with
  | .inl (.inl p) => Matrix.single i.1 i.2 (1:ℝ) p.1 p.2
  | _ => 0

private def keyD (x : Inputs (n+1) d) (j : Fin d × Fin n) : ℝ :=
  match x with
  | .inl (.inr p) => Fin.cases 0 (fun k => Matrix.single j.1 j.2 (1:ℝ) p.2 k) p.1
  | _ => 0

private def path (i : Rows (n+1) d) (j : Fin d × Fin n) (u v : ℝ) : Data (Inputs (n+1) d) :=
  fun x => 0 + u * queryD x i + v * keyD x j

private theorem mixed_score (i : Rows (n+1) d) (j : Fin d × Fin n) (o : Fin (n+1) × Fin n)
    (u v : ℝ) :
    score (path i j u v) o.1 o.2.succ - score (path i j u v) o.1 0 =
      u * (v * coefficientTensor (matrixProductPairing (K:=ℝ)) (i,j,o)) := by
  let A := Matrix.single i.1 i.2 (1:ℝ)
  let B := Matrix.single j.1 j.2 (1:ℝ)
  have ht : coefficientTensor (matrixProductPairing (K:=ℝ)) (i,j,o) = (A * B) o.1 o.2 := by
    change matrixProductPairing (matrixUnit (K:=ℝ) i.1 i.2)
      (matrixUnit j.1 j.2) (matrixUnit o.1 o.2) = _
    rw [matrixProductPairing_matrixUnit,matrix_unit_product i j o]
    rfl
  rw [ht, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
  simp only [score, path, qPort, kPort, queryD, keyD, Fin.cases_succ, Fin.cases_zero,
    mul_zero, zero_add, add_zero, Finset.sum_const_zero, sub_zero]
  apply Finset.sum_congr rfl
  intro k _
  unfold A B
  ring

/-- Projecting existing registers uses no additional mixed terms.
One key column is held fixed as the common reference. -/
theorem projected_differences_rank (P : Source (Inputs (n+1) d) s)
    (hreg : P.toProgram.StandardRegularAt 0)
    (a : (Fin (n+1) × Fin n) → Fin (expLogTracePorts P).length → ℝ)
    (ha : ∀ o z, score z o.1 o.2.succ - score z o.1 0 =
      ∑ j, a o j * (P.toProgram.eval z ((expLogTracePorts P).get j) -
        P.toProgram.eval 0 ((expLogTracePorts P).get j))) :
    rectRank (n+1) d n ≤ 2 * P.toProgram.arithmeticCount := by
  let T := coefficientTensor (matrixProductPairing (K:=ℝ) (m:=n+1) (n:=d) (p:=n))
  let baseline (o : Fin (n+1) × Fin n) :=
    ∑ j, a o j * P.toProgram.eval 0 ((expLogTracePorts P).get j)
  apply rectRank_le
  apply rectangularDecomposition_of_coefficientRankAtMost
  apply source_nonlinearRank_to_arithmeticRank P
  refine projected_program_mixed_rank P.toProgram 0 queryD keyD (expLogTracePorts P).get
    a path hreg (fun i j x => SliceJet.affine _ _ _)
    (fun e _ => baseline e.2.2) (fun _ => 0) T ?_
  intro e
  apply Eventually.of_forall
  intro p
  have he := ha e.2.2 (path e.1 e.2.1 p.1 p.2)
  rw [mixed_score] at he
  simp only [mul_sub, Finset.sum_sub_distrib] at he
  simp only [zero_add]
  rw [add_comm (baseline e.2.2)]
  exact (eq_sub_iff_add_eq.mp he).symm

end MatrixComplexity.ExactPolynomialAttention
