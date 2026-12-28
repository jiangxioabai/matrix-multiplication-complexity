import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Recovering a matrix multiplication trace from scalar Strassen attention

This file formalizes the reference normalization, the two mixed
value readouts, and the finite polynomial extraction after independent
kernel twists. The field extension that realizes those independent
twists in an arbitrary analytic circuit is a separate theorem.
-/

namespace MatrixComplexity.TensorAttention

open scoped BigOperators Matrix

noncomputable section

section Normalized

variable {I J K D : Type*} [Fintype J] [Fintype K] [Fintype D]

def strassenScore (Q : Matrix I D ℝ) (A : Matrix J D ℝ) (B : Matrix K D ℝ) (i : I) (j : J) (k : K) : ℝ :=
  (Q i ⬝ᵥ A j) + (A j ⬝ᵥ B k) + (B k ⬝ᵥ Q i)

def tensorScore (Q : Matrix I D ℝ) (A : Matrix J D ℝ) (B : Matrix K D ℝ) (i : I) (j : J) (k : K) : ℝ :=
  ∑ u, Q i u * A j u * B k u

def scorePairDen (score : I → J → K → ℝ) (i : I) : ℝ :=
  ∑ j, ∑ k, Real.exp (score i j k)

theorem scorePairDen_pos [Nonempty J] [Nonempty K] (score : I → J → K → ℝ) (i : I) :
    0 < scorePairDen score i := by
  classical
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨k⟩ := ‹Nonempty K›
  have hk' (u : J) : 0 < ∑ t, Real.exp (score i u t) :=
    (Real.exp_pos (score i u k)).trans_le
      (Finset.single_le_sum (fun t _ => (Real.exp_pos (score i u t)).le) (Finset.mem_univ k))
  exact (hk' j).trans_le (Finset.single_le_sum (fun u _ => (hk' u).le) (Finset.mem_univ j))

def scorePairProbability (score : I → J → K → ℝ) (i : I) (j : J) (k : K) : ℝ :=
  Real.exp (score i j k) / scorePairDen score i

/-- A scalar normalized output with two scalar value vectors. -/
def pairReadout (prob : J → K → ℝ) (v : J → ℝ) (w : K → ℝ) : ℝ :=
  ∑ j, ∑ k, prob j k * v j * w k

def normalizedPairAttention (score : I → J → K → ℝ) (v : J → ℝ) (w : K → ℝ) (i : I) : ℝ :=
  pairReadout (scorePairProbability score i) v w

theorem normalizedPairAttention_eq_ratio (score : I → J → K → ℝ)
    (v : J → ℝ) (w : K → ℝ) (i : I) :
    normalizedPairAttention score v w i =
      (∑ j, ∑ k, Real.exp (score i j k) * v j * w k) / scorePairDen score i := by
  unfold normalizedPairAttention pairReadout scorePairProbability
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]

def relativeScore (score : I → J → K → ℝ) (j₀ : J) (k₀ : K) (i : I) (j : J) (k : K) : ℝ :=
  score i j k - score i j₀ k₀

/-- Removing the reference score from each query is exact. -/
theorem scorePairProbability_relative [Nonempty J] [Nonempty K]
    (score : I → J → K → ℝ) (j₀ : J) (k₀ : K) (i : I) (j : J) (k : K) :
    scorePairProbability score i j k = scorePairProbability (relativeScore score j₀ k₀) i j k := by
  have he (a : J) (b : K) : Real.exp (score i a b) =
      Real.exp (score i j₀ k₀) * Real.exp (relativeScore score j₀ k₀ i a b) := by
    rw [← Real.exp_add]
    congr 1
    unfold relativeScore
    ring
  have hd : scorePairDen score i = Real.exp (score i j₀ k₀) * scorePairDen (relativeScore score j₀ k₀) i := by
    unfold scorePairDen
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => he a b)
  unfold scorePairProbability
  rw [hd, he j k]
  field_simp [Real.exp_ne_zero (score i j₀ k₀),
    (scorePairDen_pos (relativeScore score j₀ k₀) i).ne'] <;> ring

theorem normalizedPairAttention_relative [Nonempty J] [Nonempty K]
    (score : I → J → K → ℝ) (j₀ : J) (k₀ : K) (v : J → ℝ) (w : K → ℝ) (i : I) :
    normalizedPairAttention score v w i = normalizedPairAttention (relativeScore score j₀ k₀) v w i := by
  unfold normalizedPairAttention
  congr 1
  funext j k
  exact scorePairProbability_relative score j₀ k₀ i j k

theorem pairReadout_affine_left (prob : J → K → ℝ) (v a : J → ℝ) (w : K → ℝ) (t : ℝ) :
    pairReadout prob (v + t • a) w = pairReadout prob v w + t * pairReadout prob a w := by
  have h (j : J) (k : K) :
      prob j k * (v + t • a) j * w k = prob j k * v j * w k + t * (prob j k * a j * w k) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [pairReadout, h, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem pairReadout_affine_right (prob : J → K → ℝ) (v : J → ℝ) (w b : K → ℝ) (t : ℝ) :
    pairReadout prob v (w + t • b) = pairReadout prob v w + t * pairReadout prob v b := by
  have h (j : J) (k : K) :
      prob j k * v j * (w + t • b) k = prob j k * v j * w k + t * (prob j k * v j * b k) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [pairReadout, h, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The mixed direction in the original values is independent of
both base values. It extracts the corresponding bilinear readout. -/
theorem pairReadout_mixed_hasDerivAt (prob : J → K → ℝ) (v a : J → ℝ) (w b : K → ℝ) (t u : ℝ) :
    HasDerivAt (fun x => deriv (fun y => pairReadout prob (v + x • a) (w + y • b)) u)
      (pairReadout prob a b) t := by
  have hs (x : ℝ) : deriv (fun y => pairReadout prob (v + x • a) (w + y • b)) u =
      pairReadout prob (v + x • a) b := by
    have h := ((hasDerivAt_id u).mul_const (pairReadout prob (v + x • a) b)).const_add
      (pairReadout prob (v + x • a) w)
    have heq : (fun y => pairReadout prob (v + x • a) (w + y • b)) =
        fun y => pairReadout prob (v + x • a) w + y * pairReadout prob (v + x • a) b :=
      funext (pairReadout_affine_right prob (v + x • a) w b)
    rw [heq]
    simpa only [id_eq, one_mul] using h.deriv
  simp_rw [hs, pairReadout_affine_left]
  have h := ((hasDerivAt_id t).mul_const (pairReadout prob a b)).const_add (pairReadout prob v b)
  simpa only [id_eq, one_mul] using h

end Normalized

section Strassen

variable {I D : Type*} [Fintype D] {m p : ℕ}

def strassenA (Q : Matrix I D ℝ) (K : Matrix (Fin (m + 1)) D ℝ)
    (R : Matrix (Fin (p + 1)) D ℝ) : Matrix I (Fin (m + 1)) ℝ :=
  Matrix.of fun i j => (Q i + R 0) ⬝ᵥ (K j - K 0)

def strassenB (K : Matrix (Fin (m + 1)) D ℝ)
    (R : Matrix (Fin (p + 1)) D ℝ) : Matrix (Fin (m + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun j k => (K j - K 0) ⬝ᵥ (R k - R 0)

def strassenC (Q : Matrix I D ℝ) (K : Matrix (Fin (m + 1)) D ℝ)
    (R : Matrix (Fin (p + 1)) D ℝ) : Matrix (Fin (p + 1)) I ℝ :=
  Matrix.of fun k i => (Q i + K 0) ⬝ᵥ (R k - R 0)

/-- Equation (10), including the zero generator at each boundary. -/
theorem strassenScore_relative_eq (Q : Matrix I D ℝ) (K : Matrix (Fin (m + 1)) D ℝ)
    (R : Matrix (Fin (p + 1)) D ℝ) (i : I) (j : Fin (m + 1)) (k : Fin (p + 1)) :
    relativeScore (strassenScore Q K R) 0 0 i j k =
      strassenA Q K R i j + strassenB K R j k + strassenC Q K R k i := by
  simp only [relativeScore, strassenScore, strassenA, strassenB, strassenC, Matrix.of_apply, dotProduct,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

def kernelA (Q : Matrix I D ℝ) (K : Matrix (Fin (m + 1)) D ℝ)
    (R : Matrix (Fin (p + 1)) D ℝ) : Matrix I (Fin (m + 1)) ℝ :=
  Matrix.of fun i j => Real.exp (strassenA Q K R i j)

def kernelB (K : Matrix (Fin (m + 1)) D ℝ)
    (R : Matrix (Fin (p + 1)) D ℝ) : Matrix (Fin (m + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun j k => Real.exp (strassenB K R j k)

def kernelC (Q : Matrix I D ℝ) (K : Matrix (Fin (m + 1)) D ℝ)
    (R : Matrix (Fin (p + 1)) D ℝ) : Matrix (Fin (p + 1)) I ℝ :=
  Matrix.of fun k i => Real.exp (strassenC Q K R k i)

@[simp] theorem kernelA_reference (Q : Matrix I D ℝ) (K : Matrix (Fin (m + 1)) D ℝ)
    (R : Matrix (Fin (p + 1)) D ℝ) (i : I) : kernelA Q K R i 0 = 1 := by
  simp [kernelA, strassenA]

@[simp] theorem kernelB_reference_left (K : Matrix (Fin (m + 1)) D ℝ)
    (R : Matrix (Fin (p + 1)) D ℝ) (k : Fin (p + 1)) : kernelB K R 0 k = 1 := by
  simp [kernelB, strassenB]

@[simp] theorem kernelB_reference_right (K : Matrix (Fin (m + 1)) D ℝ)
    (R : Matrix (Fin (p + 1)) D ℝ) (j : Fin (m + 1)) : kernelB K R j 0 = 1 := by
  simp [kernelB, strassenB]

@[simp] theorem kernelC_reference (Q : Matrix I D ℝ) (K : Matrix (Fin (m + 1)) D ℝ)
    (R : Matrix (Fin (p + 1)) D ℝ) (i : I) : kernelC Q K R 0 i = 1 := by
  simp [kernelC, strassenC]

theorem strassenRelative_exp (Q : Matrix I D ℝ) (K : Matrix (Fin (m + 1)) D ℝ)
    (R : Matrix (Fin (p + 1)) D ℝ) (i : I) (j : Fin (m + 1)) (k : Fin (p + 1)) :
    Real.exp (relativeScore (strassenScore Q K R) 0 0 i j k) =
      kernelA Q K R i j * kernelB K R j k * kernelC Q K R k i := by
  rw [strassenScore_relative_eq, Real.exp_add, Real.exp_add] <;> rfl

def strassenDen (Q : Matrix I D ℝ) (K : Matrix (Fin (m + 1)) D ℝ)
    (R : Matrix (Fin (p + 1)) D ℝ) (i : I) : ℝ :=
  ∑ j, ∑ k, kernelA Q K R i j * kernelB K R j k * kernelC Q K R k i

theorem strassenDen_pos (Q : Matrix I D ℝ) (K : Matrix (Fin (m + 1)) D ℝ)
    (R : Matrix (Fin (p + 1)) D ℝ) (i : I) : 0 < strassenDen Q K R i := by
  unfold strassenDen
  simp_rw [← strassenRelative_exp]
  exact scorePairDen_pos (relativeScore (strassenScore Q K R) 0 0) i

theorem strassenProb_eq_kernels (Q : Matrix I D ℝ) (K : Matrix (Fin (m + 1)) D ℝ)
    (R : Matrix (Fin (p + 1)) D ℝ) (i : I) (j : Fin (m + 1)) (k : Fin (p + 1)) :
    scorePairProbability (strassenScore Q K R) i j k =
      kernelA Q K R i j * kernelB K R j k * kernelC Q K R k i / strassenDen Q K R i := by
  rw [scorePairProbability_relative _ 0 0]
  simp only [scorePairProbability, scorePairDen, strassenRelative_exp, strassenDen]

def anchorDirection (n : ℕ) : Fin (n + 1) → ℝ := Fin.cons 1 0
def tailDirection (n : ℕ) : Fin (n + 1) → ℝ := Fin.cons 0 (fun _ => 1)

theorem pairReadout_anchor (prob : Fin (m + 1) → Fin (p + 1) → ℝ) :
    pairReadout prob (anchorDirection m) (anchorDirection p) = prob 0 0 := by
  simp [pairReadout, anchorDirection, Fin.sum_univ_succ]

theorem pairReadout_tail (prob : Fin (m + 1) → Fin (p + 1) → ℝ) :
    pairReadout prob (tailDirection m) (tailDirection p) = ∑ j : Fin m, ∑ k : Fin p, prob j.succ k.succ := by
  simp [pairReadout, tailDirection, Fin.sum_univ_succ]

def strassenTailRow (Q : Matrix I D ℝ) (K : Matrix (Fin (m + 1)) D ℝ)
    (R : Matrix (Fin (p + 1)) D ℝ) (i : I) : ℝ :=
  ∑ j : Fin m, ∑ k : Fin p, kernelA Q K R i j.succ * kernelB K R j.succ k.succ * kernelC Q K R k.succ i

/-- Lemma A.1's two directions and their exact normalization ratio. -/
theorem strassenAnchor_tail_ratio (Q : Matrix I D ℝ) (K : Matrix (Fin (m + 1)) D ℝ)
    (R : Matrix (Fin (p + 1)) D ℝ) (i : I) :
    let α := normalizedPairAttention (strassenScore Q K R) (anchorDirection m) (anchorDirection p) i
    let β := normalizedPairAttention (strassenScore Q K R) (tailDirection m) (tailDirection p) i
    α = 1 / strassenDen Q K R i ∧ β = strassenTailRow Q K R i / strassenDen Q K R i ∧
      0 < α ∧ β / α = strassenTailRow Q K R i := by
  dsimp only
  let α := normalizedPairAttention (strassenScore Q K R) (anchorDirection m) (anchorDirection p) i
  let β := normalizedPairAttention (strassenScore Q K R) (tailDirection m) (tailDirection p) i
  have hD := strassenDen_pos Q K R i
  have hα : α = 1 / strassenDen Q K R i := by
    unfold α normalizedPairAttention
    rw [pairReadout_anchor, strassenProb_eq_kernels]
    simp
  have hβ : β = strassenTailRow Q K R i / strassenDen Q K R i := by
    unfold β normalizedPairAttention
    rw [pairReadout_tail]
    simp_rw [strassenProb_eq_kernels, ← Finset.sum_div] <;> rfl
  refine ⟨hα, hβ, by change 0 < α; rw [hα]; exact div_pos zero_lt_one hD, ?_⟩
  change β / α = _
  rw [hα, hβ]
  field_simp [hD.ne'] <;> ring

/-- These are the within-query ratios of Appendix A.1. No dense
kernel hypothesis is needed for the identities themselves. -/
theorem strassenProb_recovers_kernels (Q : Matrix I D ℝ) (K : Matrix (Fin (m + 1)) D ℝ)
    (R : Matrix (Fin (p + 1)) D ℝ) (i : I) (j : Fin (m + 1)) (k : Fin (p + 1)) :
    let P := scorePairProbability (strassenScore Q K R) i
    P j 0 / P 0 0 = kernelA Q K R i j ∧
      P 0 k / P 0 0 = kernelC Q K R k i ∧
      (P j k * P 0 0) / (P j 0 * P 0 k) = kernelB K R j k := by
  have hD := (strassenDen_pos Q K R i).ne'
  have hA : kernelA Q K R i j ≠ 0 := Real.exp_ne_zero _
  have hC : kernelC Q K R k i ≠ 0 := Real.exp_ne_zero _
  dsimp only
  simp only [strassenProb_eq_kernels, kernelA_reference, kernelB_reference_left, kernelB_reference_right,
    kernelC_reference, one_mul, mul_one]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hD, hA, hC] <;> ring

def valueWeightedA {U J : Type*} (A : Matrix U J ℝ) (v : J → ℝ) : Matrix U J ℝ :=
  Matrix.of fun i j => A i j * v j

/-- The matching evaluation algorithm uses two kernel products and
diagonal contractions. The normalized scalar output is exact. -/
theorem strassenAttention_twoProducts (Q : Matrix I D ℝ) (K : Matrix (Fin (m + 1)) D ℝ)
    (R : Matrix (Fin (p + 1)) D ℝ) (v : Fin (m + 1) → ℝ) (w : Fin (p + 1) → ℝ) (i : I) :
    let A := kernelA Q K R
    let B := kernelB K R
    let C := kernelC Q K R
    let M := A * B
    let Mv := valueWeightedA A v * B
    normalizedPairAttention (strassenScore Q K R) v w i =
      (∑ k, Mv i k * w k * C k i) / ∑ k, M i k * C k i := by
  let A := kernelA Q K R
  let B := kernelB K R
  let C := kernelC Q K R
  have hden : strassenDen Q K R i = ∑ k, (A * B) i k * C k i := by
    unfold strassenDen
    rw [Finset.sum_comm]
    simp_rw [Matrix.mul_apply, Finset.sum_mul] <;> rfl
  have hnum : (∑ j, ∑ k, A i j * B j k * C k i * v j * w k) =
      ∑ k, (valueWeightedA A v * B) i k * w k * C k i := by
    rw [Finset.sum_comm]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    simp only [valueWeightedA, Matrix.of_apply]
    ring
  dsimp only
  rw [normalizedPairAttention_relative _ 0 0, normalizedPairAttention_eq_ratio]
  simp only [strassenRelative_exp, scorePairDen]
  change (∑ j, ∑ k, A i j * B j k * C k i * v j * w k) / strassenDen Q K R i = _
  rw [hden, hnum]

end Strassen

section ExplicitEmbedding

variable {I : Type*} {m p : ℕ}

/-- A wide direct embedding. The first copy of the key-coordinate
space is used for QKᵀ and the second for KRᵀ. -/
def wideQueries (A : Matrix I (Fin m) ℝ) : Matrix I (Fin m ⊕ Fin m) ℝ :=
  Matrix.of fun i => Sum.elim (fun j => Real.log (A i j)) (fun _ => 0)

def wideFirstKeys (m : ℕ) : Matrix (Fin (m + 1)) (Fin m ⊕ Fin m) ℝ :=
  Matrix.of fun j => Sum.elim (fun u => if j = u.succ then 1 else 0) (fun u => if j = u.succ then 1 else 0)

def wideSecondKeys (B : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin (p + 1)) (Fin m ⊕ Fin m) ℝ :=
  Matrix.of fun k => Fin.cases 0 (fun j => Sum.elim (fun _ => 0) (fun u => Real.log (B u j))) k

private theorem wideFirstKeys_anchor (m : ℕ) : wideFirstKeys m 0 = 0 := by
  funext u
  cases u with
  | inl j => simp [wideFirstKeys, (Fin.succ_ne_zero j).symm]
  | inr j => simp [wideFirstKeys, (Fin.succ_ne_zero j).symm]

private theorem wideSecondKeys_anchor (B : Matrix (Fin m) (Fin p) ℝ) : wideSecondKeys B 0 = 0 := by
  funext u
  simp [wideSecondKeys]

theorem wide_kernelA (A : Matrix I (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (hA : ∀ i j, 0 < A i j) (i : I) (j : Fin m) :
    kernelA (wideQueries A) (wideFirstKeys m) (wideSecondKeys B) i j.succ = A i j := by
  simp only [kernelA, strassenA, Matrix.of_apply, wideFirstKeys_anchor, wideSecondKeys_anchor, sub_zero, add_zero]
  have h : (wideQueries A i ⬝ᵥ wideFirstKeys m j.succ) = Real.log (A i j) := by
    simp [dotProduct, Fintype.sum_sum_type, wideQueries, wideFirstKeys, mul_ite, eq_comm]
  rw [h, Real.exp_log (hA i j)]

theorem wide_kernelB (B : Matrix (Fin m) (Fin p) ℝ) (hB : ∀ j k, 0 < B j k) (j : Fin m) (k : Fin p) :
    kernelB (wideFirstKeys m) (wideSecondKeys B) j.succ k.succ = B j k := by
  simp only [kernelB, strassenB, Matrix.of_apply, wideFirstKeys_anchor, wideSecondKeys_anchor, sub_zero]
  have h : (wideFirstKeys m j.succ ⬝ᵥ wideSecondKeys B k.succ) = Real.log (B j k) := by
    simp [dotProduct, Fintype.sum_sum_type, wideFirstKeys, wideSecondKeys, ite_mul, eq_comm]
  rw [h, Real.exp_log (hB j k)]

theorem wide_kernelC (A : Matrix I (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (i : I) (k : Fin (p + 1)) :
    kernelC (wideQueries A) (wideFirstKeys m) (wideSecondKeys B) k i = 1 := by
  refine Fin.cases ?_ (fun j => ?_) k
  · exact kernelC_reference _ _ _ i
  · simp [kernelC, strassenC, wideFirstKeys_anchor, wideSecondKeys_anchor, dotProduct, Fintype.sum_sum_type,
      wideQueries, wideSecondKeys]

private theorem pairReadout_tail_column (prob : Fin (m + 1) → Fin (p + 1) → ℝ) (k : Fin p) :
    pairReadout prob (tailDirection m) (Pi.single k.succ 1) = ∑ j : Fin m, prob j.succ k.succ := by
  classical
  have h (j : Fin (m + 1)) :
      ∑ u, prob j u * tailDirection m j * (Pi.single k.succ 1 : Fin (p+1) → ℝ) u = prob j k.succ * tailDirection m j := by
    rw [Finset.sum_eq_single k.succ]
    · simp
    · intro u _ hu
      simp [Pi.single_apply, hu]
    · simp
  unfold pairReadout
  simp_rw [h]
  simp [tailDirection, Fin.sum_univ_succ]

/-- Actual scalar Strassen attention recovers every entry of a
positive-domain matrix product using a shared anchor output and one
tail-column mixed direction. This direct embedding uses width 2m. -/
theorem wideStrassen_recoversProduct (A : Matrix I (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (hA : ∀ i j, 0 < A i j) (hB : ∀ j k, 0 < B j k) (i : I) (k : Fin p) :
    let score := strassenScore (wideQueries A) (wideFirstKeys m) (wideSecondKeys B)
    normalizedPairAttention score (tailDirection m) (Pi.single k.succ 1) i /
      normalizedPairAttention score (anchorDirection m) (anchorDirection p) i = (A * B) i k := by
  let Q := wideQueries A
  let K := wideFirstKeys m
  let R := wideSecondKeys B
  let D := strassenDen Q K R i
  have hD : 0 < D := strassenDen_pos Q K R i
  have hone : normalizedPairAttention (strassenScore Q K R) (anchorDirection m) (anchorDirection p) i = 1 / D :=
    (strassenAnchor_tail_ratio Q K R i).1
  have htail : normalizedPairAttention (strassenScore Q K R) (tailDirection m) (Pi.single k.succ 1) i =
      (A * B) i k / D := by
    rw [normalizedPairAttention, pairReadout_tail_column]
    simp only [strassenProb_eq_kernels, Q, K, R, wide_kernelA A B hA, wide_kernelB B hB, wide_kernelC, mul_one]
    rw [Matrix.mul_apply, Finset.sum_div] <;> rfl
  change normalizedPairAttention (strassenScore Q K R) _ _ _ /
    normalizedPairAttention (strassenScore Q K R) _ _ _ = _
  rw [htail, hone]
  field_simp [hD.ne'] <;> ring

end ExplicitEmbedding

section Trace

variable {F I J K : Type*} [Field F] [Fintype I] [Fintype J] [Fintype K]

def matrixTracePairing (X : Matrix I J F) (Y : Matrix J K F) (Z : Matrix K I F) : F :=
  ∑ i, ∑ j, ∑ k, X i j * Y j k * Z k i

/-- The sum of the two-direction ratios is the paper's trace target. -/
theorem strassenTailTrace_eq_tracePairing {m p d : ℕ} (Q : Matrix I (Fin d) ℝ)
    (A : Matrix (Fin (m + 1)) (Fin d) ℝ) (B : Matrix (Fin (p + 1)) (Fin d) ℝ) :
    (∑ i,
      normalizedPairAttention (strassenScore Q A B) (tailDirection m) (tailDirection p) i /
        normalizedPairAttention (strassenScore Q A B) (anchorDirection m) (anchorDirection p) i) =
      matrixTracePairing
        (Matrix.of fun (i : I) (j : Fin m) => kernelA Q A B i j.succ)
        (Matrix.of fun (j : Fin m) (k : Fin p) => kernelB A B j.succ k.succ)
        (Matrix.of fun (k : Fin p) (i : I) => kernelC Q A B k.succ i) := by
  unfold matrixTracePairing
  apply Finset.sum_congr rfl
  intro i _
  exact (strassenAnchor_tail_ratio Q A B i).2.2.2

def coordinateProbe [DecidableEq I] [DecidableEq K] (i : I) (k : K) : Matrix K I F :=
  Matrix.of fun k' i' => if k' = k ∧ i' = i then 1 else 0

/-- Coordinate readout in the third factor recovers the product
exactly, over an arbitrary field. -/
theorem matrixTracePairing_entry [DecidableEq I] [DecidableEq K]
    (X : Matrix I J F) (Y : Matrix J K F) (i : I) (k : K) :
    matrixTracePairing X Y (coordinateProbe i k) = (X * Y) i k := by
  rw [matrixTracePairing, Matrix.mul_apply, Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single k]
    · simp [coordinateProbe]
    · intro k' _ hk'
      simp [coordinateProbe, hk']
    · simp
  · intro a _ ha
    simp [coordinateProbe, ha]
  · simp

theorem matrixTracePairing_affine (X : Matrix I J F) (Y : Matrix J K F)
    (Z W : Matrix K I F) (t : F) :
    matrixTracePairing X Y (Z + t • W) =
      matrixTracePairing X Y Z + t * matrixTracePairing X Y W := by
  have h (i : I) (j : J) (k : K) :
      X i j * Y j k * (Z + t • W) k i =
        X i j * Y j k * Z k i + t * (X i j * Y j k * W k i) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  simp only [matrixTracePairing, h, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The ordinary scalar derivative used by the trace-to-product
readout has exactly the desired matrix entry. -/
theorem matrixTracePairing_entry_hasDerivAt [DecidableEq I] [DecidableEq K]
    (X : Matrix I J ℝ) (Y : Matrix J K ℝ) (Z : Matrix K I ℝ) (i : I) (k : K) (t : ℝ) :
    HasDerivAt (fun u => matrixTracePairing X Y (Z + u • coordinateProbe i k)) ((X * Y) i k) t := by
  have h := ((hasDerivAt_id t).mul_const ((X * Y) i k)).const_add (matrixTracePairing X Y Z)
  simp_rw [matrixTracePairing_affine, matrixTracePairing_entry]
  simpa only [id_eq, one_mul] using h

end Trace

section FormalTwists

variable {F I J K : Type*} [Field F] [Fintype I] [Fintype J] [Fintype K]

abbrev TwistedPolynomial (F : Type*) [Semiring F] := Polynomial (Polynomial (Polynomial F))

private def affinePolynomial {R : Type*} [Semiring R] (constant slope : R) : Polynomial R :=
  Polynomial.C constant + Polynomial.C slope * Polynomial.X

private theorem affinePolynomial_coeffOne {R : Type*} [Semiring R] (constant slope : R) :
    (affinePolynomial constant slope).coeff 1 = slope := by
  simp [affinePolynomial, Polynomial.coeff_C_mul_X]

private def outerTwist (a x : F) : TwistedPolynomial F :=
  affinePolynomial (Polynomial.C (Polynomial.C a))
    (Polynomial.C (Polynomial.C (a * (x / a))))

private def middleTwist (a x : F) : TwistedPolynomial F :=
  Polynomial.C (affinePolynomial (Polynomial.C a) (Polynomial.C (a * (x / a))))

private def innerTwist (a x : F) : TwistedPolynomial F :=
  Polynomial.C (Polynomial.C (affinePolynomial a (a * (x / a))))

/-- The multilinear coefficient using one factor of each independent
parameter. A first-order exponential is enough in each factor. -/
def mixedTwistCoefficient (f : TwistedPolynomial F) : F := ((f.coeff 1).coeff 1).coeff 1

private theorem mixedTwistCoefficient_mul (a b c x y z : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    mixedTwistCoefficient (outerTwist a x * middleTwist b y * innerTwist c z) = x * y * z := by
  have hax : a * (x / a) = x := by field_simp [ha] <;> ring
  have hby : b * (y / b) = y := by field_simp [hb] <;> ring
  have hcz : c * (z / c) = z := by field_simp [hc] <;> ring
  unfold mixedTwistCoefficient outerTwist middleTwist innerTwist
  simp only [Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, affinePolynomial_coeffOne, hax, hby, hcz]
  rw [← map_mul, Polynomial.coeff_C_mul, affinePolynomial_coeffOne]



/-- Finite representative of the trace with twists exp(εX/A₀),
exp(δY/B₀), exp(ηZ/C₀), keeping the terms used by the mixed
coefficient. The base arrays are the nonzero kernel values. -/
def twistedTrace (A₀ : Matrix I J F) (B₀ : Matrix J K F) (C₀ : Matrix K I F)
    (X : Matrix I J F) (Y : Matrix J K F) (Z : Matrix K I F) : TwistedPolynomial F :=
  ∑ i, ∑ j, ∑ k,
    outerTwist (A₀ i j) (X i j) * middleTwist (B₀ j k) (Y j k) * innerTwist (C₀ k i) (Z k i)

/-- Equation (16): all the nonzero base kernel values cancel from
the extracted trilinear coefficient. -/
theorem twistedTrace_mixedCoefficient (A₀ : Matrix I J F) (B₀ : Matrix J K F) (C₀ : Matrix K I F)
    (ha : ∀ i j, A₀ i j ≠ 0) (hb : ∀ j k, B₀ j k ≠ 0) (hc : ∀ k i, C₀ k i ≠ 0)
    (X : Matrix I J F) (Y : Matrix J K F) (Z : Matrix K I F) :
    mixedTwistCoefficient (twistedTrace A₀ B₀ C₀ X Y Z) = matrixTracePairing X Y Z := by
  calc
    _ = ∑ i, ∑ j, ∑ k, mixedTwistCoefficient
        (outerTwist (A₀ i j) (X i j) * middleTwist (B₀ j k) (Y j k) * innerTwist (C₀ k i) (Z k i)) := by
      simp [twistedTrace, mixedTwistCoefficient, Polynomial.finsetSum_coeff]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      exact mixedTwistCoefficient_mul _ _ _ _ _ _ (ha i j) (hb j k) (hc k i)

theorem twistedTrace_recoversProduct [DecidableEq I] [DecidableEq K]
    (A₀ : Matrix I J F) (B₀ : Matrix J K F) (C₀ : Matrix K I F)
    (ha : ∀ i j, A₀ i j ≠ 0) (hb : ∀ j k, B₀ j k ≠ 0) (hc : ∀ k i, C₀ k i ≠ 0)
    (X : Matrix I J F) (Y : Matrix J K F) (i : I) (k : K) :
    mixedTwistCoefficient (twistedTrace A₀ B₀ C₀ X Y (coordinateProbe i k)) = (X * Y) i k := by
  rw [twistedTrace_mixedCoefficient A₀ B₀ C₀ ha hb hc, matrixTracePairing_entry]

end FormalTwists

end

end MatrixComplexity.TensorAttention
