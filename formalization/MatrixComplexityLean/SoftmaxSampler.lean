import MatrixComplexityLean.SoftmaxWordCost
import MatrixComplexityLean.SoftmaxInstance

/-!
# Sampling with a supplied density cap

We implement the two branches at the level of probability kernels.
The main branch draws a proposal and uses the all-zero fair-bit test.
The correction branch draws a group by integer rejection and indexes
uniformly within that group's token list. Charges include the rare branch.
-/

noncomputable section

namespace MatrixComplexity.SoftmaxSampling

open Metropolis Metropolis.Grouped RationalSampling

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [DecidableEq I]

/-- Probability of acceptance and proposal j, in terms of the fair-bit test. -/
def acceptedBits (s : I → ℤ) (i j : I) : ℝ :=
  ((1 : ℝ) / 2) ^ (s i - s j).toNat / Fintype.card I

def stepBits (s : I → ℤ) (i j : I) : ℝ :=
  acceptedBits s i j + if j = i then 1 - ∑ k, acceptedBits s i k else 0

theorem stepBits_eq (s : I → ℤ) :
    stepBits s = transition (fun i => (2 : ℝ)^s i) := by
  funext i j
  simp only [stepBits, transition, acceptedBits, accepted, scoreRatio, scoreAcceptance_eq_dyadic]

theorem stepBits_stochastic (s : I → ℤ) : RowStochastic (stepBits s) := by
  rw [stepBits_eq]
  exact transition_rowStochastic _ (fun i => zpow_pos (by norm_num) _)

def coin (V : ℕ) : ℝ := ((1 : ℝ) / 2) ^ (8 * width V)

theorem coin_eq (V : ℕ) : coin V = (2 : ℝ)^(-(8 * (width V : ℤ))) := by
  unfold coin
  rw [one_div_pow, one_div, zpow_neg, ← zpow_natCast]
  norm_cast

theorem coin_mem (V : ℕ) : 0 ≤ coin V ∧ coin V ≤ 1 :=
  ⟨by unfold coin; positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

def correctionAtom (s : I → ℤ) (d B : ℕ) (i : I) : ℝ :=
  let e := (Fintype.equivFin (ScoreGroup s)).symm
  let weights := correctionWeights s d (width (Fintype.card I)) B _ e
  (∑' k : ℕ, successAfter (List.ofFn weights) (e.symm (scoreGroup s i)).val k) /
    groupSize (scoreGroup s) (scoreGroup s i)

def samplerLaw (W : Vocabulary I J) (h : Query J) (B : ℕ) (i : I) : ℝ :=
  let V := Fintype.card I
  let d := Fintype.card J
  let s := scores W h
  (1 - coin V) * iterate (stepBits s) uniformLaw (runLength B d (width V)) i +
    coin V * correctionAtom s d B i

theorem sampler_exact (W : Vocabulary I J) (h : Query J) {B : ℕ} (hc : ValidCap W h B) :
    samplerLaw W h B = targetLaw W h := by
  let e := (Fintype.equivFin (ScoreGroup (scores W h))).symm
  have hmix := integerRetry_exact_mixture (scores W h) (Fintype.card J)
    (width (Fintype.card I)) B _ e (score_bounds W h) (le_cover _) hc.2
  funext i
  simp only [samplerLaw, stepBits_eq, coin_eq, correctionAtom]
  exact congrFun hmix.2 i

/-- Expected charge of a proposal, including its score and the fair-bit test
conditional on the previous index and on the proposed index. -/
def stepMean (s : I → ℤ) (d t : ℕ) : ℝ :=
  let V := Fintype.card I
  let q := iterate (stepBits s) uniformLaw t
  ∑ i, q i * ∑ j, uniformLaw j * drawAndScoreCharge V d (s i - s j).toNat

lemma average_le {p c : I → ℝ} {b : ℝ} (hp : IsLaw p) (hc : ∀ i, c i ≤ b) :
    ∑ i, p i * c i ≤ b := by
  calc
    _ ≤ ∑ i, p i * b := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (hp.1 i)
    _ = b := by rw [← Finset.sum_mul, hp.2, one_mul]

theorem stepMean_le (s : I → ℤ) {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    stepMean s d t ≤ 18 * (d : ℝ) := by
  unfold stepMean
  apply average_le (iterate_isLaw _ _ (stepBits_stochastic s) uniformLaw_isLaw t)
  intro i
  exact average_le uniformLaw_isLaw fun j => drawAndScoreCharge_le _ _ _ Fintype.card_pos hd

def chainMean (s : I → ℤ) (d t : ℕ) : ℝ :=
  drawAndScoreCharge (Fintype.card I) d 0 + ∑ j ∈ Finset.range t, stepMean s d j

theorem chainMean_le (s : I → ℤ) {d : ℕ} (hd : 1 ≤ d) (t : ℕ) :
    chainMean s d t ≤ 18 * ((t : ℝ) + 1) * d := by
  calc
    _ ≤ 18 * (d : ℝ) + ∑ _j ∈ Finset.range t, 18 * (d : ℝ) :=
      add_le_add (drawAndScoreCharge_le _ _ _ Fintype.card_pos hd)
        (Finset.sum_le_sum (fun j _ => stepMean_le s hd j))
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Expected operation envelope for the sampler. The multiword charge
covers the score histogram, grouped integer products and rejection sampling. -/
def samplerMeanBound (W : Vocabulary I J) (h : Query J) (B : ℕ) : ℝ :=
  let V := Fintype.card I
  let d := Fintype.card J
  let m := Fintype.card (ScoreGroup (scores W h))
  let t := runLength B d (width V)
  8 * (width V : ℝ) + (1 - coin V) * chainMean (scores W h) d t +
    coin V * correctionCharge V d (width V) t m

theorem samplerMeanBound_le (W : Vocabulary I J) (h : Query J) (B : ℕ) (hd : 1 ≤ Fintype.card J) :
    samplerMeanBound W h B ≤
      wordBudget (Fintype.card I) B (Fintype.card J) (Fintype.card (ScoreGroup (scores W h))) := by
  let t := runLength B (Fintype.card J) (width (Fintype.card I))
  have hc := coin_mem (Fintype.card I)
  unfold samplerMeanBound wordBudget
  dsimp only
  rw [← coin_eq]
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  exact (mul_le_mul_of_nonneg_left (chainMean_le (scores W h) hd t) (sub_nonneg.mpr hc.2)).trans
    (mul_le_of_le_one_left (by positivity) (sub_le_self _ hc.1))

/-- Theorem 3.5: the output atom law and the finite bound with the
original cap and the ceiling of log₂ V. -/
theorem exact_sampler_and_word_bound (W : Vocabulary I J) (h : Query J) {B : ℕ}
    (hV : 2 ≤ Fintype.card I) (hd : Fintype.card J = dimension (Fintype.card I))
    (hc : ValidCap W h B) :
    samplerLaw W h B = targetLaw W h ∧
      samplerMeanBound W h B ≤ wordConstant *
        ((Fintype.card J : ℝ) + B * (Fintype.card J : ℝ) *
          (Fintype.card J + (width (Fintype.card I) : ℝ))) := by
  have hdim := dimension_bounds _ hV
  rw [← hd] at hdim
  exact ⟨sampler_exact W h hc, (samplerMeanBound_le W h B hdim.1).trans
    (wordBudget_le _ _ _ _ Fintype.card_pos hc.1 hc.one_le hdim.2 hdim.1
      (card_scoreGroup_le _ _ (score_bounds W h)))⟩

/-- Theorem 2.2(a), with an explicit fourth power of the binary length. -/
theorem entropy_sampler (W : Vocabulary I J) (h : Query J) {B : ℕ}
    (hV : 2 ≤ Fintype.card I) (hd : Fintype.card J = dimension (Fintype.card I))
    {α : ℝ} (hα : 0 < α ∧ α < 1) (hc : Admissible α W h B) :
    samplerLaw W h B = targetLaw W h ∧
      samplerMeanBound W h B ≤ 3 * wordConstant * (Fintype.card I : ℝ)^(1-α) *
        ((width (Fintype.card I) : ℝ) + 1)^4 := by
  have hdim := dimension_bounds _ hV
  rw [← hd] at hdim
  exact ⟨sampler_exact W h hc.2.1, (samplerMeanBound_le W h B hdim.1).trans
    (wordBudget_entropy _ _ _ _ α Fintype.card_pos hc.2.1.1 hc.2.1.one_le hdim.2 hdim.1
      (card_scoreGroup_le _ _ (score_bounds W h)) hα.2.le hc.2.2)⟩

end MatrixComplexity.SoftmaxSampling
