import MatrixComplexityLean.DeltaExponentMonotonicity
import MatrixComplexityLean.AsymptoticGrowth

/-!
# Work and depth estimates for the Delta upper bound

The recursive estimates sum the cost of the rank-product construction
and of block triangular inversion. The chunk estimate converts the
finite work bound into the claimed exponent, including the last short
chunk and quadratic overhead.
-/

namespace MatrixComplexity.DeltaRule

open AsymptoticCosts Filter

/-- The work recurrence for recursive use of a fixed rank decomposition. -/
theorem rankBlock_work_le (work : ℕ → ℕ) (r overhead : ℕ)
    (h : ∀ k, work (k + 1) ≤ r * work k + overhead * r ^ (k + 1)) (k : ℕ) :
    work k ≤ (work 0 + overhead * k) * r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      work (k + 1) ≤ r * work k + overhead * r ^ (k + 1) := h k
      _ ≤ r * ((work 0 + overhead * k) * r ^ k) + overhead * r ^ (k + 1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left r ih) _
      _ = (work 0 + overhead * (k + 1)) * r ^ (k + 1) := by simp only [pow_succ]; ring

/-- At each recursive multiplication level, the two linear combinations
add a fixed depth. -/
theorem rankBlock_depth_le (depth : ℕ → ℕ) (overhead : ℕ)
    (h : ∀ k, depth (k + 1) ≤ depth k + overhead) (k : ℕ) :
    depth k ≤ depth 0 + overhead * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := h k
    rw [Nat.mul_succ]
    omega

/-- The recursive calls for the two diagonal blocks share an exponent
strictly larger than the branching factor. -/
theorem blockInverse_work_le (work : ℕ → ℕ) (r overhead : ℕ) (hr : 3 ≤ r)
    (h : ∀ k, work (k + 1) ≤ 2 * work k + overhead * r ^ k) (k : ℕ) :
    work k ≤ (work 0 + overhead) * r ^ k := by
  let A := work 0 + overhead
  have hc : 2 * A + overhead ≤ r * A := by
    have h₁ : 2 * A + overhead ≤ 3 * A := by dsimp [A]; omega
    exact h₁.trans (Nat.mul_le_mul_right A hr)
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      work (k + 1) ≤ 2 * work k + overhead * r ^ k := h k
      _ ≤ 2 * (A * r ^ k) + overhead * r ^ k :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 ih) _
      _ = (2 * A + overhead) * r ^ k := by ring
      _ ≤ (r * A) * r ^ k := Nat.mul_le_mul_right _ hc
      _ = A * r ^ (k + 1) := by rw [pow_succ]; ring

/-- The diagonal inverse calls execute in parallel. The two matrix products
add depth linear in the current number of levels. -/
theorem blockInverse_depth_le (depth : ℕ → ℕ) (overhead : ℕ)
    (h : ∀ k, depth (k + 1) ≤ depth k + overhead * (k + 1)) (k : ℕ) :
    depth k ≤ depth 0 + overhead * (k * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlevels : k * k + (k + 1) ≤ (k + 1) * (k + 1) := by nlinarith
    calc
      depth (k + 1) ≤ depth k + overhead * (k + 1) := h k
      _ ≤ depth 0 + overhead * (k * k) + overhead * (k + 1) :=
        Nat.add_le_add_right ih _
      _ = depth 0 + overhead * (k * k + (k + 1)) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hlevels) _

noncomputable def chunkCount (N m : ℕ) : ℕ := ⌈(N : ℝ) / (m : ℝ)⌉₊

/-- When chunks have length (m = N^{b+o(1)}), their rounded count has
admissible upper exponent (1-b). -/
theorem chunkCount_admissible (m : ℕ → ℕ) {b : ℝ}
    (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hm : LowerBound (fun N => (m N : ℝ)) b) :
    Admissible (fun N => (chunkCount N (m N) : ℝ)) (1 - b) := by
  intro ε hε
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [hbudget, hm ε hε, eventually_ge_atTop (1 : ℕ)] with N hN hml hpos
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hpos
  have hpow : 0 < (N : ℝ) ^ (b - ε) := Real.rpow_pos_of_pos hn _
  have hmpos : 0 < (m N : ℝ) := hpow.trans_le hml
  have hN' : (m N : ℝ) ≤ N := by exact_mod_cast hN
  have hratio : 1 ≤ (N : ℝ) / (m N : ℝ) :=
    (le_div_iff₀ hmpos).mpr (by simpa only [one_mul] using hN')
  have hceil : (chunkCount N (m N) : ℝ) ≤ (N : ℝ) / (m N : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hn.le hmpos.le)).le
  have hbound : (N : ℝ) / (m N : ℝ) ≤ (N : ℝ) ^ (1 - b + ε) := by
    calc
      _ ≤ (N : ℝ) / (N : ℝ) ^ (b - ε) := div_le_div_of_nonneg_left hn.le hpow hml
      _ = (N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (b - ε) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ (1 - b + ε) := by
        rw [show 1 - b + ε = 1 - (b - ε) by ring]
        exact (Real.rpow_sub hn (1 : ℝ) (b - ε)).symm
  exact (hceil.trans (by linarith)).trans (mul_le_mul_of_nonneg_left hbound (by norm_num))

/-- Given a finite work estimate for the chunk algorithm, the rounded
chunk count and quadratic overhead give the upper exponent of Theorem 3.1. -/
theorem batchedDeltaWork_admissible_of_chunkBound
    (m : ℕ → ℕ) (work perChunk : ℕ → ℝ) {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (hbudget : ∀ᶠ N : ℕ in atTop, m N ≤ N)
    (hm : LowerBound (fun N => (m N : ℝ)) b)
    (hchunk : Admissible perChunk (poweredOuterRankExponent b))
    (hchunkNonneg : ∀ᶠ N in atTop, 0 ≤ perChunk N)
    (hwork : ∀ᶠ N in atTop,
      work N ≤ (chunkCount N (m N) : ℝ) * perChunk N + C * (N : ℝ) ^ (2 : ℝ)) :
    Admissible work (1 - b + poweredOuterRankExponent b) := by
  let γ := 1 - b + poweredOuterRankExponent b
  have hγ : 2 ≤ γ := by dsimp [γ]; linarith [one_add_le_poweredOuterRankExponent hb]
  have hproduct : Admissible (fun N => (chunkCount N (m N) : ℝ) * perChunk N) γ := by
    intro ε hε
    let δ := ε / 2
    have hδ : 0 < δ := half_pos hε
    obtain ⟨A, hA, hAcost⟩ := chunkCount_admissible m hbudget hm δ hδ
    obtain ⟨B, hB, hBcost⟩ := hchunk δ hδ
    refine ⟨A * B, mul_pos hA hB, ?_⟩
    filter_upwards [hAcost, hBcost, hchunkNonneg, eventually_ge_atTop (1 : ℕ)] with N hNA hNB hnn hN
    have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    calc
      _ ≤ (A * (N : ℝ) ^ (1 - b + δ)) * (B * (N : ℝ) ^ (poweredOuterRankExponent b + δ)) :=
        mul_le_mul hNA hNB hnn (mul_nonneg hA.le (Real.rpow_nonneg hn.le _))
      _ = (A * B) * ((N : ℝ) ^ (1 - b + δ) * (N : ℝ) ^ (poweredOuterRankExponent b + δ)) := by ring
      _ = (A * B) * (N : ℝ) ^ (γ + ε) := by rw [← Real.rpow_add hn]; congr 1; dsimp [γ, δ]; ring
  have hreduce : ∀ᶠ N in atTop,
      work N ≤ 1 * ((chunkCount N (m N) : ℝ) * perChunk N) + C * (N : ℝ) ^ (2 : ℝ) := by
    simpa only [one_mul] using hwork
  simpa only [max_eq_left hγ] using admissible_of_overhead zero_le_one hC hproduct hreduce

end MatrixComplexity.DeltaRule
