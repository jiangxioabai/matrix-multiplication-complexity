import MatrixComplexityLean.DeltaBlockTriangularCircuit
import MatrixComplexityLean.DeltaUniformCircuitDepth
import MatrixComplexityLean.RectangularPowerRestriction
import MatrixComplexityLean.RectangularRankProgramGrowth
import MatrixComplexityLean.AsymptoticCosts

/-!
# Square multiplication at every binary recursion level

Fix one square base decomposition near the rank exponent. The rank-power
program is restricted to the desired binary size without adding gates. Its
uniform square work bound and logarithmic recursion depth supply the
multiplication providers of the block triangular inverse.
-/

noncomputable section

namespace MatrixComplexity.DeltaRule

open Filter MatrixComplexity.AsymptoticCosts
open MatrixProductVerification.AnalyticRank MatrixProductVerification.ReverseCompiler
open RectangularRankPowerProgram

variable {s rank : ℕ}

private def squareCircuitFromBase (D : RectangularDecomposition s s s rank) (hs : 1 < s) (N : ℕ) :
    MatrixProductCircuit (Fin N) (Fin N) (Fin N) := by
  let hfit : N ≤ s ^ (Nat.log s N + 1) := (Nat.lt_pow_succ_log_self hs N).le
  let product := restrictThreeCircuit D hfit hfit hfit
  exact {
    toMatrixProgram := {
      product.toMatrixProgram with
      workBound := product.program.arithmeticCount
      work_le := le_rfl }
    correct := product.correct }

private theorem squareCircuitFromBase_work (D : RectangularDecomposition s s s rank) (hs : 1 < s) (N : ℕ) :
    (squareCircuitFromBase D hs N).toMatrixProgram.workBound =
      (RectangularRankPowerProgram.code (a := 1) D hs (by norm_num) (by simp) N).arithmeticCount := by
  let hfit : N ≤ s ^ (Nat.log s N + 1) := (Nat.lt_pow_succ_log_self hs N).le
  change (restrictThreeCircuit D hfit hfit hfit).toMatrixProgram.program.arithmeticCount = _
  rw [restrictThreeCircuit_arithmeticCount, RectangularRankPowerProgram.code, restrict_arithmeticCount]

private theorem squareCircuitFromBase_binaryDepth (D : RectangularDecomposition s s s rank) (hs : 1 < s) (k : ℕ) :
    (squareCircuitFromBase D hs (2 ^ k)).toMatrixProgram.depthBound ≤
      (RankProductProgram.stepDepth (Fin s) (Fin s) (Fin s) (Fin rank) + 1) * (k + 1) := by
  let L := RankProductProgram.stepDepth (Fin s) (Fin s) (Fin s) (Fin rank)
  have hlog : Nat.log s ((2 : ℕ) ^ k) ≤ k := by
    simpa only [Nat.log_pow (by decide : (1 : ℕ) < 2) k] using
      (Nat.log_anti_left (n := (2 : ℕ) ^ k) (by decide : (1 : ℕ) < 2) (show 2 ≤ s from hs))
  change 1 + (Nat.log s ((2 : ℕ) ^ k) + 1) * L ≤ (L + 1) * (k + 1)
  calc
    _ ≤ 1 + (k + 1) * L := Nat.add_le_add_left (Nat.mul_le_mul_right L (Nat.succ_le_succ hlog)) 1
    _ ≤ (k + 1) + (k + 1) * L := Nat.add_le_add_right (Nat.succ_le_succ (Nat.zero_le k)) _
    _ = _ := by ring

/-- The square multiplication family for triangular inversion has the square
rank exponent plus any positive slack, uniformly at every binary size. -/
theorem exists_powerTwoMultiplicationProvider_near_squareExponent {ε : ℝ} (hε : 0 < ε) :
    ∃ (multiply : PowerTwoMultiplicationProvider) (A : ℝ) (D : ℕ),
      0 < A ∧ 0 < D ∧
      (∀ k, ((multiply k).toMatrixProgram.workBound : ℝ) ≤
        A * ((2 : ℝ) ^ k) ^ (rectangularRankExponent 1 + ε)) ∧
      (∀ k, (multiply k).toMatrixProgram.depthBound ≤ D * (k + 1)) ∧
      (ε ≤ 1 → ∃ s : ℕ, ∀ k, (multiply k).toMatrixProgram.depthBound ≤
        17 * (k + Nat.clog 2 s + 1)) := by
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hOne : 0 ≤ (1 : ℝ) := zero_le_one
  obtain ⟨s, rank, hs, hshape, hRank⟩ := exists_rectangularRankBase (a := 1) hOne hδ
  have hSquare : Nonempty (RectangularDecomposition s s s rank) := by
    unfold ShapeRankAtMost at hshape
    rw [show ⌈(s : ℝ) ^ (1 : ℝ)⌉₊ = s by simp] at hshape
    exact hshape
  obtain ⟨base⟩ := hSquare
  have hspos : 0 < s := zero_lt_one.trans hs
  have hcard : s * s ≤ rank := (equalOuterPairSizes_le_rank hspos hspos base).1
  have hp : (s : ℝ) ^ (1 : ℝ) ≤ (s : ℝ) := by simp
  let τ := rectangularRankExponent 1 + δ
  have hτ : 0 ≤ τ := add_nonneg ((by norm_num : (0 : ℝ) ≤ 2).trans
    (two_le_rectangularRankExponent hOne)) hδ.le
  let cost (N : ℕ) : ℝ := (squareCircuitFromBase base hs N).toMatrixProgram.workBound
  have hAdmissible : Admissible cost τ := by
    intro slack hslack
    obtain ⟨C, hC, hwork⟩ := code_work_eventually_le base hs hOne hp hcard hcard hτ hRank hslack
    refine ⟨C, hC, hwork.mono fun N hN => ?_⟩
    change ((squareCircuitFromBase base hs N).toMatrixProgram.workBound : ℝ) ≤ _
    rw [squareCircuitFromBase_work]
    exact hN
  obtain ⟨A, hA, hwork⟩ := (admissible_iff_all_positive_sizes.mp hAdmissible) δ hδ
  let D := RankProductProgram.stepDepth (Fin s) (Fin s) (Fin s) (Fin rank) + 1
  refine ⟨fun k => squareCircuitFromBase base hs (2 ^ k), A, D, hA, Nat.succ_pos _, ?_, ?_, ?_⟩
  · intro k
    have hN : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero k (by decide))
    have hexp : τ + δ = rectangularRankExponent 1 + ε := by dsimp [τ, δ]; ring
    simpa only [cost, Nat.cast_pow, Nat.cast_ofNat, hexp] using hwork ((2 : ℕ) ^ k) hN
  · intro k
    exact squareCircuitFromBase_binaryDepth base hs k
  · intro hε'
    refine ⟨s, fun k => ?_⟩
    have hr : rank ≤ s ^ 4 := rankBase_le_nat_pow (w := 1) hspos hOne
      (by norm_num) (show δ ≤ 1 by dsimp [δ]; linarith) hRank
    exact squareRankPaddingDepth_le hs hr (k := k)

end MatrixComplexity.DeltaRule
