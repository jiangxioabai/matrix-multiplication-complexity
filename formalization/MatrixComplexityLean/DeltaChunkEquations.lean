import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Chunk equations for batched Delta-Rule readouts

The residuals are computed from the state before each write, and the
readout uses the state after that write. The two prefix conventions give
the strict and inclusive masks in the paper's chunk equations.
-/

namespace MatrixComplexity.DeltaRule

open scoped BigOperators Matrix

variable {R D M : Type*} [CommRing R] [Fintype D] {steps : ℕ}

/-- A chunk uses the same scalar gate and key in every value channel. -/
structure Chunk (R : Type*) (steps : ℕ) (D M : Type*) where
  keys : Matrix (Fin steps) D R
  queries : Matrix (Fin steps) D R
  values : Matrix (Fin steps) M R
  gate : Fin steps → R

namespace Chunk

variable (C : Chunk R steps D M)

def residualAtState (S : Matrix D M R) (i : Fin steps) (c : M) : R :=
  C.gate i * (C.values i c - ∑ k, C.keys i k * S k c)

def write (i : Fin steps) (z : M → R) : Matrix D M R :=
  fun k c => C.keys i k * z c

/-- The stream starts in the incoming state and executes the chunk in order. -/
def prefixState (chunk : Chunk R steps D M) (H : Matrix D M R) : ℕ → Matrix D M R
  | 0 => H
  | n + 1 =>
    if hn : n < steps then
      let i : Fin steps := ⟨n, hn⟩
      let S := prefixState chunk H n
      S + chunk.write i (chunk.residualAtState S i)
    else prefixState chunk H n

def residuals (H : Matrix D M R) : Matrix (Fin steps) M R :=
  fun i c => C.residualAtState (C.prefixState H i.val) i c

def readouts (H : Matrix D M R) : Matrix (Fin steps) M R :=
  fun i c => ∑ k, C.queries i k * C.prefixState H (i.val + 1) k c

private def beforeSet (n : ℕ) : Finset (Fin steps) :=
  Finset.univ.filter fun j => j.val < n

private theorem mem_beforeSet (n : ℕ) (i : Fin steps) :
    i ∈ beforeSet n ↔ i.val < n := by
  simp [beforeSet]

private theorem beforeSet_succ {n : ℕ} (hn : n < steps) :
    beforeSet (n + 1) = insert (⟨n, hn⟩ : Fin steps) (beforeSet n) := by
  ext i
  simp only [mem_beforeSet, Finset.mem_insert]
  constructor
  · intro hi
    by_cases h : i.val = n
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (by omega)
  · rintro (rfl | hi)
    · exact Nat.lt_succ_self n
    · exact hi.trans (Nat.lt_succ_self n)

private theorem beforeSet_eq_univ {n : ℕ} (hn : steps ≤ n) :
    (beforeSet n : Finset (Fin steps)) = Finset.univ := by
  ext i
  simp [mem_beforeSet, i.isLt.trans_le hn]

/-- Each preceding token contributes one outer product to the streaming state. -/
theorem prefixState_eq (H : Matrix D M R) (n : ℕ) :
    C.prefixState H n = H + ∑ j ∈ beforeSet n, C.write j (C.residuals H j) := by
  induction n with
  | zero => simp [prefixState, beforeSet]
  | succ n ih =>
    by_cases hn : n < steps
    · have hnot : (⟨n, hn⟩ : Fin steps) ∉ beforeSet n := by
        rw [mem_beforeSet]
        exact Nat.lt_irrefl n
      simp only [prefixState, dite_eq_left hn, beforeSet_succ hn, Finset.sum_insert hnot]
      change C.prefixState H n + C.write ⟨n, hn⟩ (C.residuals H ⟨n, hn⟩) =
        H + (C.write ⟨n, hn⟩ (C.residuals H ⟨n, hn⟩) +
          ∑ j ∈ beforeSet n, C.write j (C.residuals H j))
      rw [ih]
      ac_rfl
    · have hle : steps ≤ n := Nat.le_of_not_gt hn
      simp only [prefixState, dite_eq_right hn, beforeSet_eq_univ (hle.trans (Nat.le_succ n))]
      simpa only [beforeSet_eq_univ hle] using ih

private theorem dot_prefixState (H : Matrix D M R) (q : D → R) (n : ℕ) (c : M) :
    (∑ k, q k * C.prefixState H n k c) =
      (∑ k, q k * H k c) +
        ∑ j ∈ beforeSet n, (∑ k, q k * C.keys j k) * C.residuals H j c := by
  rw [C.prefixState_eq H n]
  simp only [Matrix.add_apply, Matrix.sum_apply, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, write]
  congr 1
  calc
    (∑ k, ∑ j ∈ beforeSet n, q k * (C.keys j k * C.residuals H j c)) =
        ∑ j ∈ beforeSet n, ∑ k, q k * (C.keys j k * C.residuals H j c) := Finset.sum_comm
    _ = _ := by
      simp only [Finset.sum_mul, mul_assoc]

/-- Keep only entries below the diagonal. -/
def strictLower (A : Matrix (Fin steps) (Fin steps) R) : Matrix (Fin steps) (Fin steps) R :=
  fun i j => if j < i then A i j else 0

/-- Keep entries on or below the diagonal. -/
def inclusiveLower (A : Matrix (Fin steps) (Fin steps) R) : Matrix (Fin steps) (Fin steps) R :=
  fun i j => if j ≤ i then A i j else 0

private theorem strictLower_mul_apply (A : Matrix (Fin steps) (Fin steps) R)
    (Z : Matrix (Fin steps) M R) (i : Fin steps) (c : M) :
    (strictLower A * Z) i c = ∑ j ∈ beforeSet i.val, A i j * Z j c := by
  rw [Matrix.mul_apply, beforeSet, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val < i.val <;> simp [strictLower, Fin.lt_def, hj]

private theorem inclusiveLower_mul_apply (A : Matrix (Fin steps) (Fin steps) R)
    (Z : Matrix (Fin steps) M R) (i : Fin steps) (c : M) :
    (inclusiveLower A * Z) i c = ∑ j ∈ beforeSet (i.val + 1), A i j * Z j c := by
  rw [Matrix.mul_apply, beforeSet, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ≤ i
  · have hval : j.val < i.val + 1 := Nat.lt_succ_of_le hj
    simp [inclusiveLower, hj, hval]
  · have hval : ¬ j.val < i.val + 1 := fun h => hj (Nat.le_of_lt_succ h)
    simp [inclusiveLower, hj, hval]

/-- The residual equations have a lower-triangular coefficient matrix with
unit diagonal. -/
def residualMatrix : Matrix (Fin steps) (Fin steps) R :=
  1 + Matrix.diagonal C.gate * strictLower (C.keys * C.keysᵀ)

theorem residualMatrix_diagonal (i : Fin steps) : C.residualMatrix i i = 1 := by
  simp [residualMatrix, Matrix.diagonal_mul, strictLower]

theorem residualMatrix_above {i j : Fin steps} (hij : i < j) :
    C.residualMatrix i j = 0 := by
  simp [residualMatrix, Matrix.diagonal_mul, strictLower, hij.ne, not_lt_of_ge hij.le]

/-- The streamed residuals solve the unit lower-triangular chunk system. -/
theorem residualMatrix_mul_residuals (H : Matrix D M R) :
    C.residualMatrix * C.residuals H =
      Matrix.diagonal C.gate * (C.values - C.keys * H) := by
  rw [residualMatrix, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
  ext i c
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.sub_apply,
    strictLower_mul_apply]
  have hw : C.residuals H i c = C.gate i *
      (C.values i c - ∑ k, C.keys i k * C.prefixState H i.val k c) := rfl
  rw [C.dot_prefixState] at hw
  rw [hw]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  ring

/-- Applying each query after its write gives inclusive triangular masking. -/
theorem readouts_eq (H : Matrix D M R) :
    C.readouts H = C.queries * H +
      inclusiveLower (C.queries * C.keysᵀ) * C.residuals H := by
  ext i c
  simp only [readouts, Matrix.add_apply]
  rw [inclusiveLower_mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact C.dot_prefixState H (C.queries i) (i.val + 1) c

/-- Passing a chunk onward needs one matrix product in addition to the
incoming state. -/
theorem outgoingState_eq (H : Matrix D M R) :
    C.prefixState H steps = H + C.keysᵀ * C.residuals H := by
  rw [C.prefixState_eq, beforeSet_eq_univ le_rfl]
  ext i c
  simp only [Matrix.add_apply, Matrix.sum_apply, write, Matrix.mul_apply, Matrix.transpose_apply]

end Chunk

end MatrixComplexity.DeltaRule
