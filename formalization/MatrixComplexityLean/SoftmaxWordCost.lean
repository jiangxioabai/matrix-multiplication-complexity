import MatrixComplexityLean.SoftmaxSamplingCost

/-!
# Word-operation bounds for Algorithm 1

The chain works with one proposed index and its score at a time.
The costly grouped correction only runs on the all-zero coin. Keeping
the coin probability through the final estimate is essential for the
finite bound as a function of the *supplied* cap.
-/

noncomputable section

namespace MatrixComplexity.SoftmaxSampling.Metropolis.Grouped

open RationalSampling

/-- Elementary log-to-power bound, including the first two bit lengths. -/
lemma bit_square_le (n : ℕ) : (n + 1)^2 ≤ 3 * 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ 2 n]
    match n with
    | 0 => decide
    | 1 => decide
    | k + 2 => nlinarith [Nat.zero_le (k^2), Nat.zero_le k]

theorem length_le_linear (V d : ℕ) (hV : 0 < V) (hd : d ≤ (width V)^2) :
    lengthParameter d (width V) ≤ 78 * V := by
  have hb := bit_square_le (width V)
  have hc : 2 ^ width V < 2 * V := cover_lt_twice hV
  unfold lengthParameter
  nlinarith

/-- The correction cost is uniformly bounded *in expectation* over the
branch coin. No worst-case stopping bound is needed for the integer draws. -/
theorem rare_charge_uniform (V B d m : ℕ) (hV : 0 < V) (hB : B ≤ V)
    (hd : d ≤ (width V)^2) (hm : m ≤ 2 * d + 1) :
    (2 : ℝ)^(-(8 * (width V : ℤ))) *
      correctionCharge V d (width V) (runLength B d (width V)) m ≤ 2048 * (78 : ℝ)^6 := by
  have hs : correctionCharge V d (width V) (runLength B d (width V)) m ≤
      2048 * 78^6 * (2^width V)^8 := by
    calc
      _ ≤ 2048 * V^2 * (lengthParameter d (width V))^6 :=
        correctionCharge_le V B d (width V) m hV hB hm
      _ ≤ 2048 * V^2 * (78 * V)^6 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (length_le_linear V d hV hd) _)
      _ = 2048 * 78^6 * V^8 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_cover V) _)
  have hcast : (correctionCharge V d (width V) (runLength B d (width V)) m : ℝ) ≤
      2048 * (78 : ℝ)^6 * ((2 : ℝ)^width V)^8 := by exact_mod_cast hs
  have hpow : (2 : ℝ)^(8 * (width V : ℤ)) = ((2 : ℝ)^width V)^8 := by
    rw [← pow_mul, ← zpow_natCast]
    congr 1 <;> push_cast <;> ring
  rw [zpow_neg, hpow, inv_mul_le_iff₀ (by positivity)]
  simpa only [mul_comm] using hcast

/-- A draw below V fits one machine word per trial. A score costs at
most 4d operations (two reads, a product and an addition per coordinate).
We charge two operations per retry trial, two per inspected acceptance bit,
and six for comparisons, loop overhead and maintenance of the current state. -/
def drawAndScoreCharge (V d deficit : ℕ) : ℝ :=
  2 * expectedTrials V + 4 * (d : ℝ) + 2 * expectedZeroTestBits deficit + 6

theorem drawAndScoreCharge_le (V d deficit : ℕ) (hV : 0 < V) (hd : 1 ≤ d) :
    drawAndScoreCharge V d deficit ≤ 18 * (d : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold drawAndScoreCharge
  linarith [expectedTrials_lt_two hV, expectedZeroTestBits_le_two deficit]

/-- A uniform bound on the expected work, with an initial draw, the
branch-coin bits and the probability-weighted multiword branch. -/
def wordBudget (V B d m : ℕ) : ℝ :=
  8 * (width V : ℝ) + 18 * ((runLength B d (width V) : ℝ) + 1) * d +
    (2 : ℝ)^(-(8 * (width V : ℤ))) *
      correctionCharge V d (width V) (runLength B d (width V)) m

def wordConstant : ℝ := 180 + 2048 * 78^6

theorem wordConstant_pos : 0 < wordConstant := by unfold wordConstant; positivity

/-- Finite cap-dependent bound with no logarithmic loss in the ordinary branch. -/
theorem wordBudget_le (V B d m : ℕ) (hV : 0 < V) (hB : B ≤ V) (hb : 1 ≤ B)
    (hd : d ≤ (width V)^2) (hd1 : 1 ≤ d) (hm : m ≤ 2 * d + 1) :
    wordBudget V B d m ≤ wordConstant * ((d : ℝ) + B * (d : ℝ) * (d + (width V : ℝ))) := by
  have ho : 8 * width V + 18 * (runLength B d (width V) + 1) * d ≤
      180 * (d + B * d * (d + width V)) := by
    have hbd : 1 ≤ B * d := Nat.mul_le_mul hb hd1
    have hl := Nat.mul_le_mul_right (width V) hbd
    unfold runLength
    nlinarith
  have ho' : 8 * (width V : ℝ) + 18 * ((runLength B d (width V) : ℝ) + 1) * d ≤
      180 * ((d : ℝ) + B * (d : ℝ) * (d + (width V : ℝ))) := by exact_mod_cast ho
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hg : (1 : ℝ) ≤ (d : ℝ) + B * (d : ℝ) * (d + (width V : ℝ)) :=
    hd'.trans (le_add_of_nonneg_right (by positivity))
  unfold wordBudget wordConstant
  rw [add_mul]
  exact add_le_add ho' ((rare_charge_uniform V B d m hV hB hd hm).trans
    (le_mul_of_one_le_right (by positivity) hg))

theorem wordBudget_entropy (V B d m : ℕ) (α : ℝ) (hV : 0 < V) (hB : B ≤ V) (hb : 1 ≤ B)
    (hd : d ≤ (width V)^2) (hd1 : 1 ≤ d) (hm : m ≤ 2 * d + 1)
    (hα : α ≤ 1) (hcap : B ≤ ⌈(V : ℝ) ^ (1 - α)⌉₊) :
    wordBudget V B d m ≤
      3 * wordConstant * (V : ℝ) ^ (1 - α) * ((width V : ℝ) + 1)^4 := by
  let X := (V : ℝ) ^ (1 - α)
  let L : ℝ := width V
  have hx : 1 ≤ X := Real.one_le_rpow (by exact_mod_cast (Nat.succ_le_of_lt hV) : (1 : ℝ) ≤ V) (by linarith)
  have hb' : (B : ℝ) ≤ 2 * X := by
    have hh : (B : ℝ) ≤ (⌈X⌉₊ : ℝ) := Nat.cast_le.mpr hcap
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ X)]
  have h0 : 0 ≤ L := Nat.cast_nonneg _
  have hd' : (d : ℝ) ≤ L^2 := by unfold L; exact_mod_cast hd
  have hdl : (d : ℝ) + L ≤ (L + 1)^2 := by nlinarith
  have hdl' : (d : ℝ) ≤ (L + 1)^2 := by nlinarith
  have hh : (d : ℝ) ≤ X * (L + 1)^4 := by
    calc
      _ ≤ (L + 1)^2 := hdl'
      _ ≤ (L + 1)^4 := pow_le_pow_right₀ (by linarith) (by decide)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hx
  have hp : (B : ℝ) * d * (d + L) ≤ 2 * X * (L + 1)^2 * (L + 1)^2 := by
    have hx' : 0 ≤ X := by linarith
    gcongr
  calc
    _ ≤ wordConstant * ((d : ℝ) + B * (d : ℝ) * (d + L)) :=
      wordBudget_le V B d m hV hB hb hd hd1 hm
    _ ≤ wordConstant * (X * (L + 1)^4 + 2 * X * (L + 1)^2 * (L + 1)^2) :=
      mul_le_mul_of_nonneg_left (add_le_add hh hp) wordConstant_pos.le
    _ = 3 * wordConstant * X * (L + 1)^4 := by ring

end MatrixComplexity.SoftmaxSampling.Metropolis.Grouped
