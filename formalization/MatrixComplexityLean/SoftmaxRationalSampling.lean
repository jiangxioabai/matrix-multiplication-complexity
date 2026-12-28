import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat

/-!
# Exact integer-weight sampling with fair bits

One trial draws a uniform bit word from the smallest power of two
covering the total weight. Retry when it lies outside the cumulative
weight intervals. The repeat count is analyzed by its survival series.
-/

namespace MatrixComplexity.SoftmaxSampling.RationalSampling

open scoped BigOperators

/-- Decode by walking the cumulative-weight intervals. Zero weights
have empty intervals. Values at or above the total are rejected. -/
def decode : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | w :: ws, u => if u < w then some 0 else (decode ws (u - w)).map Nat.succ

def prefixWeight : List ℕ → ℕ → ℕ
  | [], _ => 0
  | _ :: _, 0 => 0
  | w :: ws, i + 1 => w + prefixWeight ws i

def weightAt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | w :: _, 0 => w
  | _ :: ws, i + 1 => weightAt ws i

private theorem map_succ_eq_some (x : Option ℕ) (i : ℕ) :
    x.map Nat.succ = some (i + 1) ↔ x = some i := by
  cases x <;> simp

private theorem map_succ_ne_some_zero (x : Option ℕ) : x.map Nat.succ ≠ some 0 := by
  cases x <;> simp

theorem decode_eq_some_iff (ws : List ℕ) (u i : ℕ) :
    decode ws u = some i ↔ prefixWeight ws i ≤ u ∧ u < prefixWeight ws i + weightAt ws i := by
  induction ws generalizing u i with
  | nil => simp [decode, prefixWeight, weightAt]
  | cons w ws ih =>
    cases i with
    | zero =>
      by_cases h : u < w
      · simp [decode, prefixWeight, weightAt, h]
      · simp [decode, prefixWeight, weightAt, h, map_succ_ne_some_zero]
    | succ i =>
      by_cases h : u < w
      · simp only [decode, if_pos h, prefixWeight, weightAt, Option.some.injEq]
        omega
      · simp only [decode, if_neg h, prefixWeight, weightAt, map_succ_eq_some, ih]
        omega

theorem prefixWeight_add_weightAt_le_sum (ws : List ℕ) (i : ℕ) :
    prefixWeight ws i + weightAt ws i ≤ ws.sum := by
  induction ws generalizing i with
  | nil => simp [prefixWeight, weightAt]
  | cons w ws ih =>
    cases i with
    | zero => simp [prefixWeight, weightAt]
    | succ i =>
      simpa only [prefixWeight, weightAt, List.sum_cons, add_assoc] using Nat.add_le_add_left (ih i) w

theorem decode_eq_none_iff (ws : List ℕ) (u : ℕ) : decode ws u = none ↔ ws.sum ≤ u := by
  induction ws generalizing u with
  | nil => simp [decode]
  | cons w ws ih =>
    by_cases h : u < w
    · simp [decode, h, List.sum_cons, show u < w + ws.sum by omega]
    · simp only [decode, if_neg h, Option.map_eq_none_iff, ih, List.sum_cons]
      omega

/-- Uniform sampling uses one integer comparison, without walking a
list of unit weights. -/
def decodeUniform (n u : ℕ) : Option ℕ := if u < n then some u else none

theorem decode_replicate_one (n u : ℕ) : decode (List.replicate n 1) u = decodeUniform n u := by
  induction n generalizing u with
  | zero => simp [decode, decodeUniform]
  | succ n ih =>
    by_cases h : u = 0
    · subst u
      simp [decode, decodeUniform, List.replicate_succ]
    · have h' : ¬u < 1 := by omega
      simp only [List.replicate_succ, decode, if_neg h', ih, decodeUniform]
      by_cases hu : u < n + 1
      · have hn : u - 1 < n := by omega
        simp [hu, hn, show u - 1 + 1 = u by omega]
      · have hn : ¬u - 1 < n := by omega
        simp [hu, hn]

theorem decode_count (ws : List ℕ) (i M : ℕ) (hM : ws.sum ≤ M) :
    ((Finset.range M).filter (fun u => decode ws u = some i)).card = weightAt ws i := by
  have h :
      (Finset.range M).filter (fun u => decode ws u = some i) =
        Finset.Ico (prefixWeight ws i) (prefixWeight ws i + weightAt ws i) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, decode_eq_some_iff]
    have hu := prefixWeight_add_weightAt_le_sum ws i
    omega
  rw [h, Nat.card_Ico]
  omega

theorem rejected_count (ws : List ℕ) (M : ℕ) :
    ((Finset.range M).filter (fun u => decode ws u = none)).card = M - ws.sum := by
  have h : (Finset.range M).filter (fun u => decode ws u = none) = Finset.Ico ws.sum M := by
    ext u
    simp [decode_eq_none_iff, and_comm]
  rw [h, Nat.card_Ico]

def width (n : ℕ) : ℕ := Nat.clog 2 n
def cover (n : ℕ) : ℕ := 2 ^ width n

theorem le_cover (n : ℕ) : n ≤ cover n := Nat.le_pow_clog (by decide) n

theorem cover_lt_twice {n : ℕ} (hn : 0 < n) : cover n < 2 * n := by
  by_cases h : n = 1
  · subst n
    simp [cover, width, Nat.clog_one_right]
  · have hn' : 1 < n := by omega
    have hk : 0 < width n := Nat.clog_pos (by decide) hn'
    have hm : (2 : ℕ) ^ (width n - 1) < n := Nat.pow_pred_clog_lt_self (by decide) hn'
    calc
      cover n = 2 ^ (width n - 1) * 2 := by
        simp only [cover, ← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hk)]
      _ < 2 * n := by omega

/-- The uniform integer proposal can be encoded by exactly this many bits. -/
theorem card_proposal_bits (n : ℕ) : Fintype.card (Fin (width n) → Bool) = cover n := by
  simp [cover, Fintype.card_fun]

noncomputable def proposalEquiv (n : ℕ) : (Fin (width n) → Bool) ≃ Fin (cover n) :=
  (Fintype.equivFin _).trans (finCongr (card_proposal_bits n))

noncomputable def rejectionProbability (n : ℕ) : ℝ := 1 - (n : ℝ) / cover n

private theorem cover_pos (n : ℕ) : 0 < (cover n : ℝ) := by
  unfold cover
  positivity

private theorem rejection_nonneg (n : ℕ) : 0 ≤ rejectionProbability n := by
  unfold rejectionProbability
  apply sub_nonneg.mpr
  apply (div_le_one (cover_pos n)).mpr
  exact_mod_cast (le_cover n)

private theorem rejection_lt_one {n : ℕ} (hn : 0 < n) : rejectionProbability n < 1 := by
  unfold rejectionProbability
  have hp : 0 < (n : ℝ) / cover n := div_pos (Nat.cast_pos.mpr hn) (cover_pos n)
  linarith

theorem one_trial_rejects (ws : List ℕ) :
    (((Finset.range (cover ws.sum)).filter (fun u => decode ws u = none)).card : ℝ) / cover ws.sum =
      rejectionProbability ws.sum := by
  rw [rejected_count, Nat.cast_sub (le_cover ws.sum)]
  unfold rejectionProbability
  rw [sub_div, div_self (cover_pos ws.sum).ne']

/-- Probability of obtaining index i after exactly k rejected trials. -/
noncomputable def successAfter (ws : List ℕ) (i k : ℕ) : ℝ :=
  rejectionProbability ws.sum ^ k *
    ((((Finset.range (cover ws.sum)).filter (fun u => decode ws u = some i)).card : ℝ) / cover ws.sum)

/-- The sum over all possible retry counts is the normalized integer
weight. Together with the finite decoder this implements exact sampling. -/
theorem exact_law (ws : List ℕ) (hws : 0 < ws.sum) (i : ℕ) :
    (∑' k : ℕ, successAfter ws i k) = (weightAt ws i : ℝ) / ws.sum := by
  unfold successAfter
  rw [decode_count ws i (cover ws.sum) (le_cover ws.sum), tsum_mul_right,
    tsum_geometric_of_lt_one (rejection_nonneg _) (rejection_lt_one hws)]
  unfold rejectionProbability
  rw [sub_sub_cancel, inv_div]
  have hw : (ws.sum : ℝ) ≠ 0 := (Nat.cast_pos.mpr hws).ne'
  field_simp [(cover_pos ws.sum).ne', hw]

theorem weightAt_ofFn {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    weightAt (List.ofFn f) i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [List.ofFn_succ, weightAt]
    · simpa [List.ofFn_succ, weightAt] using ih (fun j => f j.succ) j

theorem exact_law_ofFn {n : ℕ} (f : Fin n → ℕ) (h : 0 < ∑ i, f i) (j : Fin n) :
    (∑' k : ℕ, successAfter (List.ofFn f) j.val k) = (f j : ℝ) / ∑ i, (f i : ℝ) := by
  have hp : 0 < (List.ofFn f).sum := by simpa only [List.sum_ofFn] using h
  rw [exact_law _ hp, weightAt_ofFn, List.sum_ofFn, Nat.cast_sum]

/-- A trial is charged again exactly when all earlier trials failed.
This tail-sum expression is the expected number of trials. -/
noncomputable def expectedTrials (n : ℕ) : ℝ := ∑' k : ℕ, rejectionProbability n ^ k

theorem expectedTrials_eq {n : ℕ} (hn : 0 < n) : expectedTrials n = (cover n : ℝ) / n := by
  rw [expectedTrials, tsum_geometric_of_lt_one (rejection_nonneg _) (rejection_lt_one hn)]
  unfold rejectionProbability
  rw [sub_sub_cancel, inv_div]

theorem expectedTrials_lt_two {n : ℕ} (hn : 0 < n) : expectedTrials n < 2 := by
  rw [expectedTrials_eq hn, div_lt_iff₀ (Nat.cast_pos.mpr hn)]
  exact_mod_cast (cover_lt_twice hn)

noncomputable def expectedRetryCost (n cost : ℕ) : ℝ := ∑' k : ℕ, rejectionProbability n ^ k * cost

theorem expectedRetryCost_le {n : ℕ} (hn : 0 < n) (cost : ℕ) :
    expectedRetryCost n cost ≤ 2 * cost := by
  rw [expectedRetryCost, tsum_mul_right]
  change expectedTrials n * cost ≤ 2 * cost
  exact mul_le_mul_of_nonneg_right (expectedTrials_lt_two hn).le (Nat.cast_nonneg _)

/-- On a dyadic test, inspect fair bits until the first one or until
the prescribed length is reached. -/
noncomputable def expectedZeroTestBits (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, ((1 : ℝ) / 2) ^ j

theorem expectedZeroTestBits_eq (k : ℕ) :
    expectedZeroTestBits k = 2 * (1 - ((1 : ℝ) / 2) ^ k) := by
  induction k with
  | zero => simp [expectedZeroTestBits]
  | succ k ih =>
    rw [expectedZeroTestBits, Finset.sum_range_succ]
    change expectedZeroTestBits k + ((1 : ℝ) / 2) ^ k = _
    rw [ih, pow_succ]
    ring

theorem expectedZeroTestBits_le_two (k : ℕ) : expectedZeroTestBits k ≤ 2 := by
  rw [expectedZeroTestBits_eq]
  have hp : 0 ≤ ((1 : ℝ) / 2) ^ k := by positivity
  linarith

theorem allZeroBitWord_count (k : ℕ) :
    ((Finset.univ : Finset (Fin k → Bool)).filter (fun w => ∀ i, w i = false)).card = 1 := by
  classical
  have h : (Finset.univ : Finset (Fin k → Bool)).filter (fun w => ∀ i, w i = false) =
      {fun _ => false} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  rw [h, Finset.card_singleton]

theorem allZeroBitWord_probability (k : ℕ) :
    (((Finset.univ : Finset (Fin k → Bool)).filter (fun w => ∀ i, w i = false)).card : ℝ) /
        Fintype.card (Fin k → Bool) = ((1 : ℝ) / 2) ^ k := by
  rw [allZeroBitWord_count]
  have hc : Fintype.card (Fin k → Bool) = 2 ^ k := by
    simp [Fintype.card_fun]
  rw [hc, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_div_pow]

/-- The usual Metropolis acceptance probability for integer scores
equals the all-zero dyadic test on the positive score deficit. -/
theorem scoreAcceptance_eq_dyadic (u v : ℤ) :
    min 1 ((2 : ℝ) ^ (v - u)) = ((1 : ℝ) / 2) ^ (u - v).toNat := by
  by_cases h : u ≤ v
  · have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (v - u) := by
      simpa only [zpow_zero] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (sub_nonneg.mpr h)
    rw [min_eq_left hpow]
    have hdeficit : (u - v).toNat = 0 := by omega
    rw [hdeficit, pow_zero]
  · have hpow : (2 : ℝ) ^ (v - u) ≤ 1 := by
      simpa only [zpow_zero] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (sub_nonpos.mpr (le_of_lt (lt_of_not_ge h)))
    rw [min_eq_right hpow, one_div_pow, one_div, ← zpow_natCast]
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ u - v), ← zpow_neg]
    congr 1
    omega

end MatrixComplexity.SoftmaxSampling.RationalSampling
