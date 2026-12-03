import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Block multiplication with batched rank terms

This file verifies the finite block lift in the amortized direct-sum argument.
An outer decomposition has its terms divided into groups of `h` lanes. Within
each group, a decomposition of `h` independent inner products computes the
blocks. The independence condition makes every off-diagonal lane coefficient
zero, giving an exact factorization of the larger product tensor.
-/

namespace MatrixComplexity.DeltaRule

open scoped BigOperators

/-- Coefficient form of a rank decomposition with a finite term index. -/
structure CoefficientDecomposition {X Y Z : Type*} (T : X → Y → Z → ℝ)
    (Terms : Type*) [Fintype Terms] where
  left : Terms → X → ℝ
  right : Terms → Y → ℝ
  output : Terms → Z → ℝ
  computes : ∀ x y z, T x y z = ∑ t, left t x * right t y * output t z

namespace CoefficientDecomposition

variable {X Y Z X' Y' Z' R R' : Type*} [Fintype R] [Fintype R']

/-- Reindex the rank-one terms by a bijection. -/
def reindexTerms {T : X → Y → Z → ℝ} (D : CoefficientDecomposition T R)
    (e : R' ≃ R) : CoefficientDecomposition T R' where
  left t := D.left (e t)
  right t := D.right (e t)
  output t := D.output (e t)
  computes x y z := (D.computes x y z).trans (e.sum_comp _).symm

/-- Pull back all three coefficient indices. -/
def pullback {T : X → Y → Z → ℝ} (D : CoefficientDecomposition T R)
    (f : X' → X) (g : Y' → Y) (k : Z' → Z) :
    CoefficientDecomposition (fun x y z => T (f x) (g y) (k z)) R where
  left t x := D.left t (f x)
  right t y := D.right t (g y)
  output t z := D.output t (k z)
  computes x y z := D.computes (f x) (g y) (k z)

/-- Extend an indexed decomposition by zero factors outside an embedding. -/
noncomputable def padTerms {T : X → Y → Z → ℝ} (D : CoefficientDecomposition T R)
    (e : R ↪ R') : CoefficientDecomposition T R' where
  left := Function.extend e D.left 0
  right := Function.extend e D.right 0
  output := Function.extend e D.output 0
  computes := by
    classical
    intro x y z
    rw [D.computes]
    let f (t : R') := Function.extend e D.left 0 t x *
      Function.extend e D.right 0 t y * Function.extend e D.output 0 t z
    change (∑ t, D.left t x * D.right t y * D.output t z) = ∑ t, f t
    calc
      (∑ t, D.left t x * D.right t y * D.output t z) = ∑ t ∈ Finset.univ.map e, f t := by
        rw [Finset.sum_map]
        simp only [f, e.injective.extend_apply]
      _ = ∑ t, f t := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro t _ ht
        have hn : ¬∃ a, e a = t := by
          rintro ⟨a, rfl⟩
          exact ht (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
        simp [f, Function.extend_apply' (f := (e : R → R')) D.left (0 : R' → X → ℝ) t hn]

end CoefficientDecomposition

/-- The coefficient tensor of independent copies of a single tensor. -/
def independentCopies {H X Y Z : Type*} [DecidableEq H] (T : X → Y → Z → ℝ)
    (x : H × X) (y : H × Y) (z : H × Z) : ℝ :=
  if x.1 = y.1 ∧ x.1 = z.1 then T x.2 y.2 z.2 else 0

/-- The coefficient tensor for a product on blocks. -/
def coefficientTensorProduct {X Y Z X' Y' Z' : Type*}
    (T : X → Y → Z → ℝ) (U : X' → Y' → Z' → ℝ)
    (x : X × X') (y : Y × Y') (z : Z × Z') : ℝ :=
  T x.1 y.1 z.1 * U x.2 y.2 z.2

private theorem product_three_sums {H : Type*} [Fintype H] (a b c : H → ℝ) :
    ((∑ i, a i) * (∑ j, b j)) * (∑ k, c k) =
      ∑ i, ∑ j, ∑ k, a i * b j * c k := by
  rw [Fintype.sum_mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]

private theorem group_contraction {H X Y Z R : Type*} [Fintype H] [DecidableEq H]
    [Fintype R] {T : X → Y → Z → ℝ}
    (E : CoefficientDecomposition (independentCopies (H := H) T) R)
    (a b c : H → ℝ) (x : X) (y : Y) (z : Z) :
    (∑ t, (∑ i, a i * E.left t (i, x)) * (∑ j, b j * E.right t (j, y)) *
      (∑ k, c k * E.output t (k, z))) = (∑ i, a i * b i * c i) * T x y z := by
  calc
    (∑ t, (∑ i, a i * E.left t (i, x)) * (∑ j, b j * E.right t (j, y)) *
      (∑ k, c k * E.output t (k, z))) =
      ∑ t, ∑ i, ∑ j, ∑ k,
        (a i * E.left t (i, x)) * (b j * E.right t (j, y)) *
          (c k * E.output t (k, z)) := by
        apply Finset.sum_congr rfl
        intro t _
        apply product_three_sums
    _ = ∑ i, ∑ j, ∑ k, ∑ t,
          (a i * E.left t (i, x)) * (b j * E.right t (j, y)) *
            (c k * E.output t (k, z)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, ∑ k, (a i * b j * c k) * independentCopies T (i, x) (j, y) (k, z) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro k _
          rw [E.computes, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t _
          ring
    _ = ∑ i, (a i * b i * c i) * T x y z := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single i]
            · simp [independentCopies]
            · intro k _ hk
              simp [independentCopies, Ne.symm hk]
            · simp
          · intro j _ hj
            simp [independentCopies, Ne.symm hj]
          · simp
    _ = (∑ i, a i * b i * c i) * T x y z := by rw [Finset.sum_mul]

/-- Replace each group of outer scalar products by its shared inner batch. -/
noncomputable def groupedBlockLift {Q H R X Y Z X' Y' Z' : Type*}
    [Fintype Q] [Fintype H] [DecidableEq H] [Fintype R]
    {T : X → Y → Z → ℝ} {U : X' → Y' → Z' → ℝ}
    (D : CoefficientDecomposition T (Q × H))
    (E : CoefficientDecomposition (independentCopies (H := H) U) R) :
    CoefficientDecomposition (coefficientTensorProduct T U) (Q × R) where
  left t x := ∑ h, D.left (t.1, h) x.1 * E.left t.2 (h, x.2)
  right t y := ∑ h, D.right (t.1, h) y.1 * E.right t.2 (h, y.2)
  output t z := ∑ h, D.output (t.1, h) z.1 * E.output t.2 (h, z.2)
  computes := by
    intro x y z
    rw [Fintype.sum_prod_type]
    symm
    calc
      _ = ∑ q, (∑ h, D.left (q, h) x.1 * D.right (q, h) y.1 *
          D.output (q, h) z.1) * U x.2 y.2 z.2 := by
        apply Finset.sum_congr rfl
        intro q _
        exact group_contraction E (fun h => D.left (q, h) x.1) (fun h => D.right (q, h) y.1)
          (fun h => D.output (q, h) z.1) x.2 y.2 z.2
      _ = coefficientTensorProduct T U x y z := by
        simp only [coefficientTensorProduct]
        rw [← Finset.sum_mul, ← Fintype.sum_prod_type' (fun q h =>
          D.left (q, h) x.1 * D.right (q, h) y.1 * D.output (q, h) z.1), ← D.computes]

/-- The entry coefficient tensor of rectangular multiplication. -/
def rectangularCoefficients {I J K : Type*} [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (x : I × J) (y : J × K) (z : I × K) : ℝ :=
  if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

/-- Indexing larger matrix entries by a block index and an internal index. -/
def splitBlockPair {a b a' b' : ℕ} (x : Fin (a * a') × Fin (b * b')) :
    (Fin a × Fin b) × (Fin a' × Fin b') :=
  let i := finProdFinEquiv.symm x.1
  let j := finProdFinEquiv.symm x.2
  ((i.1, j.1), (i.2, j.2))

private theorem block_index_eq_iff {a b : ℕ} (i j : Fin (a * b)) :
    i = j ↔ (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 ∧
      (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 :=
  (finProdFinEquiv.symm.injective.eq_iff).symm.trans Prod.ext_iff

/-- Larger entry coefficients are the product of their block and internal coefficients. -/
theorem rectangularCoefficients_splitBlock {a b c a' b' c' : ℕ}
    (x : Fin (a * a') × Fin (b * b')) (y : Fin (b * b') × Fin (c * c'))
    (z : Fin (a * a') × Fin (c * c')) :
    rectangularCoefficients x y z =
      rectangularCoefficients (splitBlockPair x).1 (splitBlockPair y).1 (splitBlockPair z).1 *
        rectangularCoefficients (splitBlockPair x).2 (splitBlockPair y).2 (splitBlockPair z).2 := by
  let P := (splitBlockPair x).1.1 = (splitBlockPair z).1.1 ∧
    (splitBlockPair x).1.2 = (splitBlockPair y).1.1 ∧
    (splitBlockPair y).1.2 = (splitBlockPair z).1.2
  let R := (splitBlockPair x).2.1 = (splitBlockPair z).2.1 ∧
    (splitBlockPair x).2.2 = (splitBlockPair y).2.1 ∧
    (splitBlockPair y).2.2 = (splitBlockPair z).2.2
  have htest : x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 ↔ P ∧ R := by
    simp only [P, R, splitBlockPair, block_index_eq_iff]
    tauto
  change (if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0 : ℝ) =
    (if P then 1 else 0) * (if R then 1 else 0)
  by_cases hp : P <;> by_cases hr : R <;> simp [htest, hp, hr]

abbrev BatchedCoefficientDecomposition (h a b c r : ℕ) :=
  CoefficientDecomposition
    (independentCopies (H := Fin h) (rectangularCoefficients (I := Fin a) (J := Fin b) (K := Fin c)))
    (Fin r)

private def splitBatchedBlockPair {H : Type*} {a b a' b' : ℕ}
    (x : H × (Fin (a * a') × Fin (b * b'))) : (H × (Fin a × Fin b)) × (Fin a' × Fin b') :=
  ((x.1, (splitBlockPair x.2).1), (splitBlockPair x.2).2)

private theorem independentCopies_splitBlock {H : Type*} [DecidableEq H]
    {a b c a' b' c' : ℕ} (x : H × (Fin (a * a') × Fin (b * b')))
    (y : H × (Fin (b * b') × Fin (c * c'))) (z : H × (Fin (a * a') × Fin (c * c'))) :
    independentCopies rectangularCoefficients x y z =
      coefficientTensorProduct (independentCopies rectangularCoefficients) rectangularCoefficients
        (splitBatchedBlockPair x) (splitBatchedBlockPair y) (splitBatchedBlockPair z) := by
  by_cases hb : x.1 = y.1 ∧ x.1 = z.1
  · have hyz : y.1 = z.1 := hb.1.symm.trans hb.2
    simpa [independentCopies, coefficientTensorProduct, splitBatchedBlockPair, hb, hyz] using
      rectangularCoefficients_splitBlock x.2 y.2 z.2
  · simp [independentCopies, coefficientTensorProduct, splitBatchedBlockPair, hb]

/-- The blocked product batch has a rank budget of `q * r'` after grouping
the `r` outer terms into `q` groups of at most `h` terms. -/
noncomputable def batchedCoefficientBlockLift {h a b c a' b' c' r r' q : ℕ}
    (hcapacity : r ≤ q * h) (D : BatchedCoefficientDecomposition h a b c r)
    (E : BatchedCoefficientDecomposition h a' b' c' r') :
    BatchedCoefficientDecomposition h (a * a') (b * b') (c * c') (q * r') := by
  let grouped := (D.padTerms (Fin.castLEEmb hcapacity)).reindexTerms finProdFinEquiv
  let blocked := (groupedBlockLift grouped E).reindexTerms finProdFinEquiv.symm
  have hcoeff : independentCopies (H := Fin h)
        (rectangularCoefficients (I := Fin (a * a')) (J := Fin (b * b')) (K := Fin (c * c'))) =
      fun x y z => coefficientTensorProduct (independentCopies rectangularCoefficients)
        rectangularCoefficients (splitBatchedBlockPair x) (splitBatchedBlockPair y)
        (splitBatchedBlockPair z) := by
    funext x y z
    exact independentCopies_splitBlock x y z
  unfold BatchedCoefficientDecomposition
  rw [hcoeff]
  exact blocked.pullback splitBatchedBlockPair splitBatchedBlockPair splitBatchedBlockPair

/-- The explicit geometric rank budget after `k+1` levels of the block lift. -/
noncomputable def batchedCoefficientPowers {h a b c r q : ℕ} (hcapacity : r ≤ q * h)
    (D : BatchedCoefficientDecomposition h a b c r) :
    (k : ℕ) → BatchedCoefficientDecomposition h (a ^ (k + 1)) (b ^ (k + 1))
      (c ^ (k + 1)) (r * q ^ k)
  | 0 => by simpa using D
  | k + 1 => by
      have hr : q * (r * q ^ k) = r * q ^ (k + 1) := by rw [pow_succ']; ac_rfl
      rw [pow_succ' a (k + 1), pow_succ' b (k + 1), pow_succ' c (k + 1), ← hr]
      exact batchedCoefficientBlockLift hcapacity D (batchedCoefficientPowers hcapacity D k)

/-- Restrict a batched decomposition to one of its independent products. -/
def restrictCoefficientCopy {h a b c r : ℕ} (u : Fin h)
    (D : BatchedCoefficientDecomposition h a b c r) :
    CoefficientDecomposition (rectangularCoefficients (I := Fin a) (J := Fin b) (K := Fin c))
      (Fin r) := by
  simpa [independentCopies] using
    D.pullback (fun x => (u, x)) (fun y => (u, y)) (fun z => (u, z))

/-- The same geometric budget applies to a single matrix multiplication
of each powered shape, by choosing one lane of the batch. -/
noncomputable def singleCoefficientPowers {h a b c r q : ℕ} (u : Fin h)
    (hcapacity : r ≤ q * h) (D : BatchedCoefficientDecomposition h a b c r) (k : ℕ) :
    CoefficientDecomposition
      (rectangularCoefficients (I := Fin (a ^ (k + 1))) (J := Fin (b ^ (k + 1)))
        (K := Fin (c ^ (k + 1)))) (Fin (r * q ^ k)) :=
  restrictCoefficientCopy u (batchedCoefficientPowers hcapacity D k)

/-- Restrict a larger rectangular decomposition to smaller dimensions by
injecting its row, inner and column coordinate indices. -/
def restrictRectangularShape {a b c A B C r : ℕ} (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C)
    (D : CoefficientDecomposition
      (rectangularCoefficients (I := Fin A) (J := Fin B) (K := Fin C)) (Fin r)) :
    CoefficientDecomposition
      (rectangularCoefficients (I := Fin a) (J := Fin b) (K := Fin c)) (Fin r) := by
  let e := Fin.castLEEmb ha
  let f := Fin.castLEEmb hb
  let g := Fin.castLEEmb hc
  have heq : rectangularCoefficients (I := Fin a) (J := Fin b) (K := Fin c) =
      fun x y z => rectangularCoefficients (e x.1, f x.2) (f y.1, g y.2) (e z.1, g z.2) := by
    funext x y z
    simp only [rectangularCoefficients, e.injective.eq_iff, f.injective.eq_iff, g.injective.eq_iff]
  rw [heq]
  exact D.pullback (fun x : Fin a × Fin b => (e x.1, f x.2))
    (fun y : Fin b × Fin c => (f y.1, g y.2)) (fun z : Fin a × Fin c => (e z.1, g z.2))

end MatrixComplexity.DeltaRule
