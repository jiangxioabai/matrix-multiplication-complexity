import MatrixComplexityLean.SoftmaxOrthogonalVectors
import MatrixComplexityLean.SoftmaxRationalSampling
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Ternary softmax instances and the deterministic greedy algorithm

Finite types let the lower bounds use the block and tag coordinates
directly. Index renaming and padding preserve the row scores.
-/

noncomputable section

namespace MatrixComplexity.SoftmaxSampling

open OV Metropolis

def Ternary (x : ℤ) : Prop := x = -1 ∨ x = 0 ∨ x = 1

theorem ternary_product {x y : ℤ} (hx : Ternary x) (hy : Ternary y) :
    -1 ≤ x * y ∧ x * y ≤ 1 := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide

variable {I J : Type*} [Fintype I] [Fintype J]

/-- W is fixed before h is known. This separation is also used by
the block construction in the two reductions. -/
structure Vocabulary (I J : Type*) where
  row : I → J → ℤ
  valid : ∀ i j, Ternary (row i j)

structure Query (J : Type*) where
  coord : J → ℤ
  valid : ∀ j, Ternary (coord j)

def scores (W : Vocabulary I J) (h : Query J) (i : I) : ℤ :=
  dotInt (W.row i) h.coord

theorem score_bounds (W : Vocabulary I J) (h : Query J) (i : I) :
    -(Fintype.card J : ℤ) ≤ scores W h i ∧ scores W h i ≤ (Fintype.card J : ℤ) := by
  have hmul (j : J) := ternary_product (W.valid i j) (h.valid j)
  unfold scores dotInt
  constructor
  · calc
      _ = ∑ _j : J, (-1 : ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j _ => (hmul j).1)
  · calc
      _ ≤ ∑ _j : J, (1 : ℤ) := Finset.sum_le_sum (fun j _ => (hmul j).2)
      _ = _ := by simp

def targetLaw (W : Vocabulary I J) (h : Query J) : I → ℝ :=
  weightLaw (fun i => (2 : ℝ)^scores W h i)

def ValidCap (W : Vocabulary I J) (h : Query J) (B : ℕ) : Prop :=
  B ≤ Fintype.card I ∧ ∀ i, (Fintype.card I : ℝ) * targetLaw W h i ≤ B

def Promise (α : ℝ) (W : Vocabulary I J) (h : Query J) : Prop :=
  ∀ i, targetLaw W h i ≤ (Fintype.card I : ℝ)^(-α)

def Admissible (α : ℝ) (W : Vocabulary I J) (h : Query J) (B : ℕ) : Prop :=
  Promise α W h ∧ ValidCap W h B ∧ B ≤ ⌈(Fintype.card I : ℝ)^(1 - α)⌉₊

def Far (W : Vocabulary I J) (h : Query J) : Prop :=
  1 / 4 ≤ tvDistance (targetLaw W h) uniformLaw

theorem target_isLaw [Nonempty I] (W : Vocabulary I J) (h : Query J) :
    IsLaw (targetLaw W h) :=
  weightLaw_isLaw _ (fun _ => zpow_pos (by norm_num) _)

theorem ValidCap.one_le [Nonempty I] {W : Vocabulary I J} {h : Query J} {B : ℕ}
    (hc : ValidCap W h B) : 1 ≤ B := by
  classical
  have h1 : (1 : ℝ) ≤ B := densityCap_one_le (fun i => (2 : ℝ)^scores W h i)
    (fun _ => zpow_pos (by norm_num) _) hc.2
  exact_mod_cast h1

def dimension (V : ℕ) : ℕ := ⌈(Real.logb 2 V)^2⌉₊

theorem dimension_bounds (V : ℕ) (hv : 2 ≤ V) :
    1 ≤ dimension V ∧ dimension V ≤ (RationalSampling.width V)^2 := by
  have hv' : (2 : ℝ) ≤ V := by exact_mod_cast hv
  have hpos : 0 < (V : ℝ) := by linarith
  have hL : 1 ≤ Real.logb 2 (V : ℝ) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), one_mul]
    exact Real.log_le_log (by norm_num) hv'
  have hu : Real.logb 2 (V : ℝ) ≤ RationalSampling.width V := by
    have h : (V : ℝ) ≤ (2 : ℝ)^RationalSampling.width V := by
      exact_mod_cast (show V ≤ 2^RationalSampling.width V from RationalSampling.le_cover V)
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    simpa only [Real.log_pow] using Real.log_le_log hpos h
  unfold dimension
  constructor
  · have h : 0 < (Real.logb 2 (V : ℝ))^2 := pow_pos (by linarith) _
    exact Nat.ceil_pos.mpr h
  · apply Nat.ceil_le.mpr
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by linarith) hu _

section Scan

variable {A : Type*}

/-- A left-to-right scan. Ties preserve the first maximum. -/
def scan (s : A → ℤ) (best : A) : List A → A
  | [] => best
  | i :: rest => scan s (if s best < s i then i else best) rest

theorem scan_max (s : A → ℤ) (a : A) (xs : List A) :
    s a ≤ s (scan s a xs) ∧ ∀ i ∈ xs, s i ≤ s (scan s a xs) := by
  induction xs generalizing a with
  | nil => simp [scan]
  | cons b xs ih =>
    rw [scan]
    let winner := if s a < s b then b else a
    obtain ⟨hw, ht⟩ := ih winner
    have h : s a ≤ s winner ∧ s b ≤ s winner := by
      unfold winner
      split <;> omega
    refine ⟨h.1.trans hw, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.2.trans hw
    · exact ht i hi

def greedyWork (d n : ℕ) : ℕ := 4 * d + n * (4 * d + 3)

/-- Theorem 2.2(c). The list of remaining indices has length V−1.
Each step reads two coordinates per product, accumulates the score,
and compares with the current maximum. -/
theorem greedy_scan (W : Vocabulary I J) (h : Query J) (first : I) (rest : List I)
    (hcover : ∀ i, i = first ∨ i ∈ rest) (hlen : rest.length + 1 = Fintype.card I)
    (hd : 1 ≤ Fintype.card J) :
    (∀ i, scores W h i ≤ scores W h (scan (scores W h) first rest)) ∧
      greedyWork (Fintype.card J) rest.length ≤ 7 * Fintype.card I * Fintype.card J := by
  constructor
  · intro i
    obtain ⟨ha, hb⟩ := scan_max (scores W h) first rest
    rcases hcover i with rfl | hin
    · exact ha
    · exact hb i hin
  · rw [← hlen, greedyWork]
    nlinarith [Nat.mul_le_mul_left rest.length hd]

end Scan

end MatrixComplexity.SoftmaxSampling
