import MatrixComplexityLean.BatchedTop1Verification
import MatrixComplexityLean.VerificationArithmeticPaths
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Parity obstruction for translated-orthant comparison paths

A published translated-orthant argument associates a parity row to each
rational test on a fixed accepting path. Whenever a reflected slack vector
annihilates a row, the corresponding test must have the same outcome. This
module proves the finite-dimensional obstruction and applies it to the
actual padded Top-1 input arrays. The rational leading-term argument is a
separate source of the test parity hypotheses.
-/

noncomputable section

namespace MatrixComplexity.BatchedTop1

open MatrixProductVerification MatrixProductVerification.AnalyticRank Set
open scoped BigOperators Topology

private theorem parity_card_le {C L : Type*} [Fintype C] [Fintype L]
    (row : C → L → ZMod 2)
    (hsep : ∀ b : L → ZMod 2, (∀ i, ∑ j, row i j * b j = 0) → b = 0) :
    Fintype.card L ≤ Fintype.card C := by
  classical
  let signature (b : L → ZMod 2) (i : C) : ZMod 2 := ∑ j, row i j * b j
  have hinj : Function.Injective signature := by
    intro a b hab
    apply sub_eq_zero.mp
    apply hsep (a - b)
    intro i
    have h := congrFun hab i
    change (∑ j, row i j * a j) = (∑ j, row i j * b j) at h
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h, sub_self]
  have hpow : (2 : ℕ) ^ Fintype.card L ≤ 2 ^ Fintype.card C := by
    simpa only [Fintype.card_fun, ZMod.card] using Fintype.card_le_of_injective signature hinj
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow

/-- Reflect selected positive slacks around the translated orthant corner. -/
def reflectedClaim {L : Type*} (corner slack : L → ℝ) (flip : L → ZMod 2) : L → ℝ :=
  fun j => corner j + if flip j = 0 then slack j else -slack j

theorem reflectedClaim_in_orthant_iff {L : Type*} (corner slack : L → ℝ) (flip : L → ZMod 2)
    (hpos : ∀ j, 0 < slack j) : (∀ j, corner j ≤ reflectedClaim corner slack flip j) ↔ flip = 0 := by
  constructor
  · intro h
    funext j
    change flip j = 0
    by_contra hj
    have hbad := h j
    rw [reflectedClaim, if_neg hj] at hbad
    have hlt : corner j + -slack j < corner j := by
      simpa only [add_zero] using add_lt_add_right (neg_neg_of_pos (hpos j)) (corner j)
    exact hlt.not_ge hbad
  · rintro rfl j
    have hle : corner j ≤ corner j + slack j := le_add_of_nonneg_right (hpos j).le
    simpa [reflectedClaim] using hle

/-- Every sign reflection of a sufficiently small positive slack vector lies
inside the original open region around the orthant corner. -/
theorem exists_reflectedClaim_mem_of_isOpen {L : Type*} [Fintype L] (corner : L → ℝ)
    {U : Set (L → ℝ)} (hU : IsOpen U) (hcorner : corner ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ slack : L → ℝ, (∀ j, 0 < slack j ∧ slack j < δ) →
      ∀ flip : L → ZMod 2, reflectedClaim corner slack flip ∈ U := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hcorner)
  refine ⟨δ, hδ, fun slack hs flip => hball ?_⟩
  rw [ball_pi corner hδ]
  intro j _
  have habs : |reflectedClaim corner slack flip j - corner j| = slack j := by
    unfold reflectedClaim
    rw [add_sub_cancel_left]
    split_ifs <;> simp [abs_of_pos (hs j).1]
  rw [Metric.mem_ball, Real.dist_eq, habs]
  exact (hs j).2

/-- If each test of a finite arithmetic accepting path is preserved by the
kernel of its parity row, then that path has at least as many comparisons
as independent slacks. Correctness is required only on the reflected inputs. -/
theorem translatedOrthant_comparison_path_of_parities {X L : Type*} [Fintype L]
    (tree : ArithmeticDecisionTree X 0) (path : ArithmeticPath X)
    (hpath : path ∈ tree.paths .empty []) (corner slack : L → ℝ) (hpos : ∀ j, 0 < slack j)
    (claimInput : (L → ℝ) → X → ℝ) {U : Set (L → ℝ)}
    (hcorrect : ∀ z ∈ U, tree.accepts .empty (claimInput z) ↔ ∀ j, corner j ≤ z j)
    (hregion : ∀ flip : L → ZMod 2, reflectedClaim corner slack flip ∈ U)
    (hregular : ∀ flip : L → ZMod 2,
      path.program.StandardRegularAt (claimInput (reflectedClaim corner slack flip)))
    (parity : Fin path.tests.length → L → ZMod 2)
    (hsign : ∀ (flip : L → ZMod 2) (i : Fin path.tests.length),
      (∑ j, parity i j * flip j) = 0 →
      (path.tests.get i).sign.holds ((path.tests.get i).difference
        (path.program.eval (claimInput (reflectedClaim corner slack flip))))) :
    Fintype.card L ≤ path.tests.length ∧ path.tests.length ≤ tree.comparisonBound := by
  have hsep (flip : L → ZMod 2) (hk : ∀ i, ∑ j, parity i j * flip j = 0) : flip = 0 := by
    let input := claimInput (reflectedClaim corner slack flip)
    have hreal : path.realized input := by
      refine ⟨hregular flip, ?_⟩
      intro test ht
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
      exact hsign flip i (hk i)
    have haccept : tree.accepts .empty input :=
      ((tree.accepts_iff_exists_path .empty input []).mpr ⟨path, hpath, hreal⟩).1
    exact (reflectedClaim_in_orthant_iff corner slack flip hpos).mp
      ((hcorrect _ (hregion flip)).mp haccept)
  constructor
  · simpa only [Fintype.card_fin] using parity_card_le parity hsep
  · simpa only [List.length_nil, zero_add] using (tree.path_costs .empty [] path hpath).2

/-- Coordinates of the two arrays supplied to the padded Top-1 tree. -/
abbrev PaddedTop1Coordinate (m n rowPad candidatePad extra : ℕ) :=
  (Fin (m + rowPad) × PaddedFeature n extra) ⊕ (Fin (n + 1 + candidatePad) × PaddedFeature n extra)

def matrixClaimCorner {m n : ℕ} (A : Fin m → Fin n → ℝ) (B : Fin n → Fin n → ℝ) :
    Fin m × Fin n → ℝ :=
  fun ij => matMul A B ij.1 ij.2

/-- The query and candidate entries of the paper's one-orientation square
embedding, supplied in the arithmetic tree's input coordinate space. -/
def paddedTop1ClaimInput {m n : ℕ} (rowPad candidatePad extra : ℕ)
    (A : Fin m → Fin n → ℝ) (B : Fin n → Fin n → ℝ) (claim : Fin m × Fin n → ℝ) :
    PaddedTop1Coordinate m n rowPad candidatePad extra → ℝ
  | .inl q => paddedQueries rowPad extra A (fun i j => claim (i, j)) q.1 q.2
  | .inr w => paddedCandidates candidatePad extra B w.1 w.2

def paddedAnchorPredicate {m n : ℕ} (rowPad candidatePad extra : ℕ)
    (A : Fin m → Fin n → ℝ) (B : Fin n → Fin n → ℝ) (claim : Fin m × Fin n → ℝ) : Prop :=
  ∀ i : Fin m, IsFirstMax
    (paddedScores rowPad candidatePad extra A B (fun i j => claim (i, j)) (Fin.castAdd rowPad i))
    (Fin.castAdd candidatePad (0 : Fin (n + 1)))

theorem paddedAnchorPredicate_iff_orthant {m n : ℕ} (rowPad candidatePad extra : ℕ)
    (A : Fin m → Fin n → ℝ) (B : Fin n → Fin n → ℝ) (claim : Fin m × Fin n → ℝ) :
    paddedAnchorPredicate rowPad candidatePad extra A B claim ↔ ∀ j, matrixClaimCorner A B j ≤ claim j := by
  constructor
  · intro h ij
    exact (padded_anchor_iff rowPad candidatePad extra A B (fun i j => claim (i, j)) ij.1).mp (h ij.1) ij.2
  · intro h i
    exact (padded_anchor_iff rowPad candidatePad extra A B (fun i j => claim (i, j)) i).mpr (fun j => h (i, j))

/-- The comparison lower bound for the padded matrix geometry, conditional
on the parity certificates of an accepting arithmetic path. -/
theorem paddedTop1_comparison_path_of_parities {m n : ℕ} (rowPad candidatePad extra : ℕ)
    (tree : ArithmeticDecisionTree (PaddedTop1Coordinate m n rowPad candidatePad extra) 0)
    (path : ArithmeticPath (PaddedTop1Coordinate m n rowPad candidatePad extra))
    (hpath : path ∈ tree.paths .empty []) (A : Fin m → Fin n → ℝ) (B : Fin n → Fin n → ℝ)
    (slack : Fin m × Fin n → ℝ) (hpos : ∀ j, 0 < slack j) {U : Set (Fin m × Fin n → ℝ)}
    (hcorrect : ∀ z ∈ U, tree.accepts .empty (paddedTop1ClaimInput rowPad candidatePad extra A B z) ↔
      paddedAnchorPredicate rowPad candidatePad extra A B z)
    (hregion : ∀ flip : Fin m × Fin n → ZMod 2, reflectedClaim (matrixClaimCorner A B) slack flip ∈ U)
    (hregular : ∀ flip : Fin m × Fin n → ZMod 2, path.program.StandardRegularAt
      (paddedTop1ClaimInput rowPad candidatePad extra A B (reflectedClaim (matrixClaimCorner A B) slack flip)))
    (parity : Fin path.tests.length → Fin m × Fin n → ZMod 2)
    (hsign : ∀ (flip : Fin m × Fin n → ZMod 2) (i : Fin path.tests.length), (∑ j, parity i j * flip j) = 0 →
      (path.tests.get i).sign.holds ((path.tests.get i).difference (path.program.eval
        (paddedTop1ClaimInput rowPad candidatePad extra A B (reflectedClaim (matrixClaimCorner A B) slack flip))))) :
    m * n ≤ path.tests.length ∧ path.tests.length ≤ tree.comparisonBound := by
  have h := translatedOrthant_comparison_path_of_parities tree path hpath (matrixClaimCorner A B) slack hpos
    (paddedTop1ClaimInput rowPad candidatePad extra A B)
    (fun z hz => (hcorrect z hz).trans (paddedAnchorPredicate_iff_orthant rowPad candidatePad extra A B z))
    hregion hregular parity hsign
  simpa only [Fintype.card_prod, Fintype.card_fin] using h

end MatrixComplexity.BatchedTop1
