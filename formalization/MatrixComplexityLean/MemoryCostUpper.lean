import MatrixComplexityLean.MemoryRates

/-! # Uniform upper estimate for arbitrary memory sequences -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open CircuitWork AsymptoticCosts DeltaRule Functional Filter
open scoped Topology
variable {a b x y : ℝ} {M : ℕ → ℕ}

theorem admissible_of_power_le {f : ℕ → ℝ} (a : ℝ)
    (h : ∀ᶠ n in atTop, f n ≤ (n:ℝ)^a) : Admissible f a := by
  have hp := PowerGrowth.nat.rpow a
  rw [one_mul] at hp
  exact hp.upper.reduce h

theorem eventually_power_le {f : ℕ → ℝ} (hf : Admissible f a) (hab : a < b) :
    ∀ᶠ n in atTop, f n ≤ (n:ℝ)^b := by
  simpa only [add_sub_cancel] using eventually_le_rpow_of_admissible hf (sub_pos.mpr hab)

theorem growth_dominates {f g : ℕ → ℝ} (hf : Admissible f a) (hg : LowerBound g b)
    (hab : a < b) : ∀ᶠ n in atTop, f n ≤ g n := by
  obtain ⟨c,hc,hc'⟩ := exists_between hab
  have h : ∀ᶠ n : ℕ in atTop, (n:ℝ)^c ≤ g n := by
    simpa only [sub_sub_cancel] using hg _ (sub_pos.mpr hc')
  exact (eventually_power_le hf hc).and h |>.mono fun _ e => e.1.trans e.2

theorem square_growth : PowerGrowth (fun n : ℕ => (n:ℝ)^2) 2 := by
  simpa using PowerGrowth.nat.pow 2

theorem block_ge (M : ℕ → ℕ) (n : ℕ) :
    (blockSize (deficit n (M n)) : ℝ) ≤ 2*effective M n := by
  have hk : (Nat.sqrt (deficit n (M n)) : ℝ)^2 ≤ (effective M n)^2 := by
    rw [effective_sq]
    exact_mod_cast (Nat.sqrt_le' _).trans (le_max_right 1 _)
  unfold blockSize
  push_cast
  nlinarith [effective_ge M n]

theorem cost_upper (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (hm : Admissible (effective M) b) : Admissible (cost a M) (tradeoff a b) := by
  let u (n : ℕ) := blockSize (deficit n (M n))
  let d (n : ℕ) := side a n
  have hu : Admissible (fun n => (u n:ℝ)) b :=
    (hm.scale (by norm_num : (0:ℝ) < 2)).reduce (Eventually.of_forall (block_ge M))
  have hd := side_growth ha.le
  have hw : Admissible (fun n => (rectWork (u n) (d n) (u n):ℝ)) (rankOmega b a b) := by
    rcases hb.eq_or_lt with e|hb'
    · subst b
      rw [rankOmega_outer_zero ha.le]
      have h := (hu.mul hu (Eventually.of_forall fun _ => Nat.cast_nonneg _)).mul
        hd.upper (Eventually.of_forall fun _ => Nat.cast_nonneg _)
      rw [zero_add,zero_add] at h
      apply (h.scale (by norm_num : (0:ℝ) < 2)).reduce
      filter_upwards with n
      have hh : (rectWork (u n) (d n) (u n):ℝ) ≤ (u n:ℝ)*u n * ((d n:ℝ)*2) := by
        exact_mod_cast rectWork_le (naiveProvides (u n) (d n) (u n))
      exact hh.trans_eq (by unfold d; ring)
    let w (n : ℕ) := max (u n) (side b n)
    have hg : PowerGrowth (fun n => (w n:ℝ)) b := by
      constructor
      · apply (hu.add (side_growth hb).upper).reduce
        filter_upwards with n
        exact_mod_cast (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _) :
          w n ≤ u n + side b n)
      · exact fun ε he => ((side_growth hb).lower ε he).mono fun n h =>
          h.trans (Nat.cast_le.mpr (le_max_right _ _))
    apply (equal_outer_work hb ha.le hg hd (fun h => (hb'.ne' h).elim)
      (fun h => (ha.ne' h).elim)).reduce
    filter_upwards with n
    exact Nat.cast_le.mpr ((rectWork_mono (le_max_left _ _) le_rfl (le_max_left _ _)).trans
      (rectWork_le (cyclicWork_spec (w n) (d n)).1))
  have hex : 2 ≤ tradeoff a b := le_max_left _ _
  have hh := (hw.weaken (show rankOmega b a b ≤ tradeoff a b from le_max_right _ _)).add
    ((hd.mul PowerGrowth.nat).upper.weaken (show a + 1 ≤ tradeoff a b by linarith))
  apply (hh.add ((square_growth.upper.scale (by norm_num : (0:ℝ) < 5)).weaken hex)).reduce
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [fullBudget,Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using!
    (Nat.cast_le (α := ℝ)).mpr (block_upper hn (side a n) (M n))

end MatrixComplexity.MemoryRecomputationAttention
