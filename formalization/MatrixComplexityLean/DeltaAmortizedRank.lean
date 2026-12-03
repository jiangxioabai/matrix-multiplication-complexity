import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Amortized growth of ranks in the delta-rule lower bound

This is the limiting step of Lemma 5.3 of *The Arithmetic Complexity of
Batched Delta-Rule Readouts*. After `k+1` levels, `g k` is the rank budget
for `h` products. The build recurrence and the single-product lower bound
are hypotheses here. They need to be obtained by a block construction and
the rectangular exponent, respectively.
-/

namespace MatrixComplexity.DeltaRule

/-- The number of batches when `r` products are grouped by `h`. -/
noncomputable def amortizedBatchCount (h r : ℕ) : ℕ := ⌈(r : ℝ) / h⌉₊

private theorem base_le_of_power_le (a q initial : ℝ) (hq : 0 ≤ q)
    (hp : ∀ k : ℕ, a ^ (k + 1) ≤ initial * q ^ k) : a ≤ q := by
  by_contra! hbad
  have ha : 0 < a := hq.trans_lt hbad
  have hq' : 0 < q := by
    by_contra! hn
    have hz : q = 0 := le_antisymm hn hq
    have htwo : a ^ 2 ≤ 0 := by simpa [hz] using hp 1
    exact (not_le_of_gt (pow_pos ha 2)) htwo
  have hratio : 1 < a / q := (one_lt_div hq').mpr hbad
  have hbounded (k : ℕ) : (a / q) ^ k ≤ initial / a := by
    apply (le_div_iff₀ ha).mpr
    calc
      (a / q) ^ k * a = a ^ (k + 1) / q ^ k := by rw [div_pow, pow_succ]; ring
      _ ≤ initial := (div_le_iff₀ (pow_pos hq' _)).mpr (hp k)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (initial / a) hratio
  exact hN.not_ge (hbounded N)

/-- The finite rank growth recurrence bounds the per-level growth base. -/
theorem amortized_base_le_batchCount (h r : ℕ) (a : ℝ) (g : ℕ → ℝ) (hstart : g 0 ≤ r)
    (hstep : ∀ k : ℕ, g (k + 1) ≤ (amortizedBatchCount h r : ℝ) * g k)
    (hlower : ∀ k : ℕ, a ^ (k + 1) ≤ g k) : a ≤ amortizedBatchCount h r := by
  let q : ℝ := amortizedBatchCount h r
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hb (k : ℕ) : g k ≤ (r : ℝ) * q ^ k := by
    induction k with
    | zero => simpa using hstart
    | succ k ih =>
        calc
          g (k + 1) ≤ q * g k := hstep k
          _ ≤ q * ((r : ℝ) * q ^ k) := mul_le_mul_of_nonneg_left ih hq
          _ = (r : ℝ) * q ^ (k + 1) := by rw [pow_succ]; ring
  exact base_le_of_power_le a q r hq (fun k => (hlower k).trans (hb k))

/-- The growth recurrence and a tensor-power lower bound imply the
amortized direct-sum inequality with the `-1` term. -/
theorem amortized_rank_lowerBound_of_recurrence (h r : ℕ) (hh : 0 < h) (a : ℝ) (g : ℕ → ℝ)
    (hstart : g 0 ≤ r) (hstep : ∀ k : ℕ, g (k + 1) ≤ (amortizedBatchCount h r : ℝ) * g k)
    (hlower : ∀ k : ℕ, a ^ (k + 1) ≤ g k) : (h : ℝ) * (a - 1) ≤ r := by
  have hhreal : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hceil : (amortizedBatchCount h r : ℝ) ≤ (r : ℝ) / h + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg r) hhreal.le)).le
  have hbase := (amortized_base_le_batchCount h r a g hstart hstep hlower).trans hceil
  have hsmall : a - 1 ≤ (r : ℝ) / h := by linarith
  simpa [mul_comm] using (le_div_iff₀ hhreal).mp hsmall

end MatrixComplexity.DeltaRule
