import MatrixComplexityLean.DeltaCompiledCosts
import MatrixComplexityLean.DeltaOptimalWork

/-!
# Asymptotic work and depth of the compiled Delta family

Each fixed exponent slack may choose a different nonuniform circuit
family. The matrix subprogram budgets control actual circuits with the
standard finite input and output indices.
-/

namespace MatrixComplexity.DeltaRule

open AsymptoticCosts Filter Set MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler

private theorem arithmetic_primitives_of_divisionFree {X : Type*} {n : ℕ}
    (P : Program X n) (h : P.DivisionFree) : P.UsesPrimitives univ ∅ := by
  induction P with
  | empty => trivial
  | push prev gate ih =>
    refine ⟨ih h.1, ?_⟩
    cases gate with
    | constant _ => exact mem_univ _
    | input _ => trivial
    | add _ _ => trivial
    | sub _ _ => trivial
    | unary _ _ => exact False.elim h.2
    | binary _ _ _ => exact Or.inl h.2

/-- For each size, the common bounds for the chunk products and inverse.
The first pair bounds arithmetic work and the second pair bounds depth. -/
def HasDeltaSubprogramBounds (N m R I L J : ℕ) : Prop :=
  ∃ ops : ChunkSubprogramFamily N m N m,
    (∀ i, (ops i).gram.program.arithmeticCount ≤ R ∧ (ops i).gram.depthBound ≤ L) ∧
    (∀ i, (ops i).stateProduct.program.arithmeticCount ≤ R ∧ (ops i).stateProduct.depthBound ≤ L) ∧
    (∀ i, (ops i).residualProduct.program.arithmeticCount ≤ R ∧ (ops i).residualProduct.depthBound ≤ L) ∧
    (∀ i, (ops i).outgoingProduct.program.arithmeticCount ≤ R ∧ (ops i).outgoingProduct.depthBound ≤ L) ∧
    (∀ i, (ops i).inverse.program.arithmeticCount ≤ I ∧ (ops i).inverse.depthBound ≤ J)

/-- The two-phase compiler realizes the claimed Delta work and depth from
the corresponding rectangular and inverse subprogram bounds. -/
theorem exists_compiledDelta_with_depth_constant (m : ℕ → ℕ) {b ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε)
    (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hm : LowerBound (fun N => (m N : ℝ)) b)
    {D : ℝ} (hD : 0 < D) (hsub : ∃ A > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ∃ R I L J : ℕ, HasDeltaSubprogramBounds N (m N) R I L J ∧
        (↑(7 * R + I) : ℝ) ≤ A * (N : ℝ) ^ (poweredOuterRankExponent b + ε / 2) ∧
        (↑(2 * L + 1 + J) : ℝ) ≤ D * Real.log (N : ℝ) ^ 2 ∧
        (↑(5 * L + 4) : ℝ) ≤ D * Real.log (N : ℝ)) :
    ∃ A > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      ∃ C : ArithmeticDeltaCircuit N N (m N), C.Computes ∧ C.program.DivisionFree ∧
        (C.program.arithmeticCount : ℝ) ≤ A * (N : ℝ) ^ (1 - b + poweredOuterRankExponent b + ε) ∧
        (C.program.depth : ℝ) ≤ 2 * D * (Real.log (N : ℝ) ^ 2 +
          ((N : ℝ) / (m N : ℝ)) * Real.log (N : ℝ)) := by
  obtain ⟨A, hA, hprov⟩ := hsub
  obtain ⟨Q, hQ, hcount⟩ := chunkCount_admissible m hbudget hm (ε / 2) (half_pos hε)
  refine ⟨Q * A + 10, by positivity, ?_⟩
  filter_upwards [hprov, hcount, hbudget, hm 1 zero_lt_one, eventually_ge_atTop (2 : ℕ)]
    with N hp hc hNm hmp hN
  obtain ⟨R, I, L, J, ⟨ops, hG, hS, hZ, hY, hI⟩, hwork, hprep, hlag⟩ := hp
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : 0 < (N : ℝ) := zero_lt_one.trans_le hN'
  have hmpos : 0 < m N := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hn _).trans_le hmp)
  let code := compiledCanonicalDelta hmpos ops
  have hfree : code.DivisionFree := compiledCanonicalDelta_divisionFree hmpos ops
  refine ⟨⟨code.length, code.program, fun t c => code.port (t, c)⟩,
    ⟨arithmetic_primitives_of_divisionFree _ hfree, fun input =>
      ⟨code.program.standardRegularAt_of_divisionFree hfree input,
        compiledCanonicalDelta_value hmpos ops input⟩⟩, hfree, ?_, ?_⟩
  · have hcode := compiledCanonicalDelta_work_le_matrixWork hmpos hNm ops
      (fun i => (hG i).1) (fun i => (hS i).1) (fun i => (hZ i).1) (fun i => (hY i).1) (fun i => (hI i).1)
    have hcast : (code.arithmeticCount : ℝ) ≤ (chunkCount N (m N) : ℝ) *
        (↑(7 * R + I) : ℝ) + 10 * (N : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      exact_mod_cast hcode
    have hprod := mul_le_mul hc hwork (Nat.cast_nonneg _) (by positivity :
      0 ≤ Q * (N : ℝ) ^ (1 - b + ε / 2))
    have hprod' : (chunkCount N (m N) : ℝ) * (↑(7 * R + I) : ℝ) ≤
        (Q * A) * (N : ℝ) ^ (1 - b + poweredOuterRankExponent b + ε) := by
      refine hprod.trans_eq ?_
      rw [mul_mul_mul_comm, ← Real.rpow_add hn]
      congr 2
      ring
    have hγ : 2 ≤ 1 - b + poweredOuterRankExponent b + ε := by
      linarith [one_add_le_poweredOuterRankExponent hb]
    have hquad := Real.rpow_le_rpow_of_exponent_le hN' hγ
    change (code.arithmeticCount : ℝ) ≤ _
    linarith
  · have hcode := compiledCanonicalDelta_depth_le_matrixDepth hmpos ops
      (fun i => (hG i).2) (fun i => (hS i).2) (fun i => (hZ i).2) (fun i => (hY i).2) (fun i => (hI i).2)
    have hl := Real.log_nonneg hN'
    have hrounded := scheduledDepth_le_rounded N (m N) code.program.depth _ _ hmpos hNm hD.le hl
      hcode hprep hlag
    change (code.program.depth : ℝ) ≤ _
    nlinarith [mul_nonneg hD.le (sq_nonneg (Real.log (N : ℝ)))]

/-- The two-phase compiler realizes the claimed Delta work and depth from
the corresponding rectangular and inverse subprogram bounds. -/
theorem exists_compiledDelta_at_exponent_of_subprograms (m : ℕ → ℕ) {b ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε)
    (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hm : LowerBound (fun N => (m N : ℝ)) b)
    (hsub : ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∃ R I L J : ℕ, HasDeltaSubprogramBounds N (m N) R I L J ∧
        (↑(7 * R + I) : ℝ) ≤ A * (N : ℝ) ^ (poweredOuterRankExponent b + ε / 2) ∧
        (↑(2 * L + 1 + J) : ℝ) ≤ D * Real.log (N : ℝ) ^ 2 ∧
        (↑(5 * L + 4) : ℝ) ≤ D * Real.log (N : ℝ)) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ᶠ N : ℕ in atTop,
      ∃ C : ArithmeticDeltaCircuit N N (m N), C.Computes ∧ C.program.DivisionFree ∧
        (C.program.arithmeticCount : ℝ) ≤ A * (N : ℝ) ^ (1 - b + poweredOuterRankExponent b + ε) ∧
        (C.program.depth : ℝ) ≤ D * (Real.log (N : ℝ) ^ 2 +
          ((N : ℝ) / (m N : ℝ)) * Real.log (N : ℝ)) := by
  obtain ⟨A, D, hA, hD, hprov⟩ := hsub
  obtain ⟨B,hB,h⟩ := exists_compiledDelta_with_depth_constant m hb hε hbudget hm hD ⟨A,hA,hprov⟩
  exact ⟨B,2*D,hB,by positivity,h⟩

end MatrixComplexity.DeltaRule
