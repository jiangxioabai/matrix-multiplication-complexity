import MatrixComplexityLean.CacheUpper
import MatrixComplexityLean.CacheSecondLayer

/-! # Update exponents for polynomial sizes -/

noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates
open MatrixProductVerification Tame CircuitWork AsymptoticCosts DeltaRule Filter

variable {a b c : ℝ} {N k d L : ℕ}

def gamma (L : ℕ) (a b : ℝ) :=
  if L ≤ 1 then rankOmega b a a
  else if L = 2 then max (rankOmega b a a) (rankOmega 1 b a)
  else max (rankOmega b a a) (rankOmega 1 1 a)

theorem block_growth (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Admissible (fun n => (blockCost (side a n) (side b n) (side c n):ℝ)) (rankOmega a b c) := by
  obtain ⟨h₁,_,h₃⟩ := omega_pairs ha hb hc
  have h := weighted_work_upper ha hc hb
  rw [rankOmega_rotate a c b,rankOmega_symm c b a] at h
  have h' := ((((h.add (weighted_work_upper ha hb hc)).add
    (((side_growth ha).mul (side_growth hb)).upper.weaken h₁)).add
    (((side_growth ha).mul (side_growth hc)).upper.weaken h₃)).add
    ((side_growth ha).upper.weaken (le_trans (le_add_of_nonneg_right hb) h₁)))
  simpa only [weightedWork,blockCost,Nat.cast_add,Nat.cast_mul] using h'

theorem base_growth (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Admissible (fun n => (baseCost (side b n) (side a n):ℝ)) (rankOmega b a a) := by
  simpa only [weightedWork, baseCost,Nat.cast_add,Nat.cast_mul] using
    (weighted_work_upper hb ha ha).add
      (((side_growth hb).mul (side_growth ha)).upper.weaken (omega_pairs hb ha ha).1)

theorem level_growth (L : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Admissible (fun n => (levelCost L (side b n) n (side a n):ℝ)) (gamma L a b) := by
  by_cases h1 : L ≤ 1
  · simpa only [levelCost,gamma,if_pos h1,add_zero] using base_growth ha hb
  by_cases h2 : L = 2
  · have h := block_growth hb zero_le_one ha
    rw [rankOmega_symm b 1 a,rankOmega_rotate a 1 b] at h
    have hu := ((base_growth ha hb).weaken (le_max_left _ (rankOmega 1 b a))).add
      ((h.add (block_growth zero_le_one hb ha)).weaken (le_max_right _ _))
    simpa only [levelCost,gamma,if_neg h1,if_pos h2,Nat.cast_add,side_unit] using hu
  · have hu := ((base_growth ha hb).weaken (le_max_left _ (rankOmega 1 1 a))).add
      ((block_growth zero_le_one zero_le_one ha).weaken (le_max_right _ _))
    simpa only [levelCost,gamma,if_neg h1,if_neg h2,Nat.cast_add,side_unit] using hu

def work (L : ℕ) (a b : ℝ) (arb : Bool) (N : ℕ) : ℝ :=
  updateCost L (side b N) N (side a N) arb false

theorem growth_upper (hL : 0 < L) (ha : 0 ≤ a) (hb : 0 ≤ b) (arb : Bool) :
    Admissible (work L a b arb) (gamma L a b) := by
  have hp : 0 < (depthFactor L : ℝ) := by unfold depthFactor; positivity
  apply ((level_growth L ha hb).scale hp).reduce
  exact Eventually.of_forall fun N => by
    unfold work
    exact_mod_cast update_upper L (side b N) N (side a N) arb false

theorem edits_le (hb' : b ≤ 1) (hn : 0 < N) : side b N ≤ N := by
  apply Nat.ceil_le.mpr
  simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (N:ℝ)) hb'

theorem projection_lower (wilkie : Wilkie)
    (hL : 0 < L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (arb : Bool) : LowerBound (work L a b arb) (rankOmega b a a) := by
  apply (weighted_growth hb ha ha).lower.transfer (show (0:ℝ)<2 by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hn
  unfold weightedRank work
  exact_mod_cast first_layer_lower wilkie hL (edits_le hb' hn)
    (update_mem L (side b N) N (side a N) arb false)

/-- A subproblem on one quarter of the length has room for every
control coordinate at every strictly positive polynomial width. -/
theorem control_slack (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, side a (N/4) + 4 ≤ side a N := by
  have hp : 0 < (4:ℝ)^a - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) ha)
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)/4)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))
  filter_upwards [ht.eventually_ge_atTop (5 / ((4:ℝ)^a - 1))] with N hn
  have he : (N:ℝ)^a = 4^a * ((N:ℝ)/4)^a := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity)]
    ring_nf
  have hr : ((N/4:ℕ):ℝ) ≤ (N:ℝ)/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
    exact_mod_cast Nat.div_mul_le_self N 4
  have h₁ := Real.rpow_le_rpow (by positivity) hr ha.le
  have h₂ := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg (N/4)) a)
  have h₃ := side_ge a N
  rw [he] at h₃
  rw [div_le_iff₀ hp] at hn
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_add,Nat.cast_ofNat]
  change (⌈((N/4:ℕ):ℝ)^a⌉₊:ℝ) + 4 ≤ _
  linarith

theorem restricted_rank_lower {f : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ᶠ N in atTop, weightedRank a b c (N/4) ≤ 2*f N) :
    LowerBound f (rankOmega a b c) := by
  let e := rankOmega a b c
  apply lowerBound_of_scaled_bound (C:=8^e * 2) (by positivity)
  filter_upwards [h,eventually_ge_atTop 8] with N hn hN
  have hu : (N:ℝ) ≤ 8*((N/4:ℕ):ℝ) := by exact_mod_cast (show N ≤ 8*(N/4) by omega)
  apply (Real.rpow_le_rpow (Nat.cast_nonneg _) hu (omega_nonneg ha hb hc)).trans
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((weighted_exact_lower ha hb hc (by omega)).trans hn) (by positivity)

theorem two_lower (wilkie : Wilkie)
    (hL : 2 ≤ L) (ha : 0 < a) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (arb : Bool) : LowerBound (work L a b arb) (rankOmega 1 b a) := by
  apply restricted_rank_lower zero_le_one hb ha.le
  filter_upwards [control_slack ha,eventually_ge_atTop 8] with N hN hn
  let m := side b (N/4)
  have hm : m ≤ N/4 := edits_le hb' (by omega)
  have hmk : m ≤ side b N :=
    Nat.ceil_mono (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (Nat.div_le_self N 4)) hb)
  have h := second_layer_lower (m:=m) (n:=N-m) (p:=side a N-2) wilkie hL
    (edits_le hb' (by omega : 0 < N)) hmk (by omega) (by omega)
    (update_mem L (side b N) N (side a N) arb false)
  have hr := rectRank_mono (show N/4 ≤ N-m by omega) (le_refl m)
    (show side a (N/4) ≤ side a N-2 by omega)
  unfold weightedRank work
  rw [side_unit]
  exact_mod_cast hr.trans h

theorem three_lower (wilkie : Wilkie)
    (hL : 3 ≤ L) (ha : 0 < a) (hb' : b ≤ 1)
    (arb : Bool) : LowerBound (work L a b arb) (rankOmega 1 1 a) := by
  apply restricted_rank_lower zero_le_one zero_le_one ha.le
  filter_upwards [control_slack ha,eventually_ge_atTop 8] with N hN hn
  have h := third_layer_lower (m:=N/4) (n:=N/4) wilkie hL
    (edits_le hb' (by omega : 0 < N)) (side_pos _ (by omega)) (by omega) hN
    (update_mem L (side b N) N (side a N) arb false)
  unfold weightedRank work
  rw [side_unit]
  exact_mod_cast h

theorem lower_max {f : ℕ → ℝ} (ha : LowerBound f a) (hb : LowerBound f b) :
    LowerBound f (max a b) := by
  rcases le_total a b with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem growing_width (wilkie : Wilkie)
    (hL : 0 < L) (ha : 0 < a) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (arb : Bool) : PowerGrowth (work L a b arb) (gamma L a b) := by
  refine ⟨growth_upper hL ha.le hb arb,?_⟩
  have hp := projection_lower wilkie hL ha.le hb hb' arb
  unfold gamma
  split
  · exact hp
  split
  · exact lower_max hp (two_lower wilkie (by omega) ha hb hb' arb)
  · exact lower_max hp (three_lower wilkie (by omega) ha hb' arb)

theorem omega_zero_third (ha : 0 ≤ a) (hb : 0 ≤ b) : rankOmega a b 0 = a+b := by
  refine le_antisymm ?_ (omega_pairs ha hb le_rfl).1
  simpa using omega_le_of_upper (weighted_entrywise ha hb (le_refl 0))

theorem blockCost_mono {u v d U V D : ℕ} (hu : u ≤ U) (hv : v ≤ V) (hd : d ≤ D) :
    blockCost u v d ≤ blockCost U V D := by
  unfold blockCost
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (rectWork_mono hu hd hv) (rectWork_mono hu hv hd)) (Nat.mul_le_mul hu hv))
    (Nat.mul_le_mul hu hd)) hu

theorem levelCost_mono {u v d U V D : ℕ} (L : ℕ) (hu : u ≤ U) (hv : v ≤ V) (hd : d ≤ D) :
    levelCost L u v d ≤ levelCost L U V D := by
  apply Nat.add_le_add (Nat.add_le_add (rectWork_mono hu hd hd) (Nat.mul_le_mul hu hd))
  split
  · exact le_rfl
  split
  · exact Nat.add_le_add (blockCost_mono hu hv hd) (blockCost_mono hv hu hd)
  · exact blockCost_mono hv hv hd

/-- Theorem 1.1, asymptotic part. Even width N^(1+o(1)) suffices.
This includes all sequences d = Θ(N). -/
theorem linear_width (wilkie : Wilkie)
    {d : ℕ → ℕ} (hd : PowerGrowth (fun N => (d N:ℝ)) 1)
    (arb : Bool) :
    PowerGrowth (fun N => (updateCost 3 1 N (d N) arb false:ℝ)) (rankOmega 1 1 1) := by
  let U (N : ℕ) := max (d N) N
  let M (N : ℕ) := min (d N) N
  have hu : PowerGrowth (fun N => (U N:ℝ)) 1 := by
    simpa [U] using hd.max PowerGrowth.nat
  have hm : PowerGrowth (fun N => (M N:ℝ)) 1 := by
    refine ⟨hd.upper.reduce (Eventually.of_forall fun N => Nat.cast_le.mpr (min_le_left _ _)),?_⟩
    intro ε hε
    filter_upwards [hd.lower ε hε,PowerGrowth.nat.lower ε hε] with N h1 h2
    simpa [M] using le_min h1 h2
  constructor
  · have hg : gamma 3 1 0 = rankOmega 1 1 1 := by
      simp only [gamma,if_neg (by decide : ¬ (3:ℕ) ≤ 1),if_neg (by decide : (3:ℕ) ≠ 2)]
      rw [rankOmega_rotate 0 1 1,omega_zero_third zero_le_one zero_le_one,
        max_eq_right (omega_pairs zero_le_one zero_le_one zero_le_one).1]
    have h := ((level_growth 3 zero_le_one (le_refl 0)).reindex (m:=U) hu zero_lt_one).scale
      (show (0:ℝ) < depthFactor 3 by norm_num [depthFactor])
    rw [one_mul,hg] at h
    apply h.reduce
    apply Eventually.of_forall
    intro N
    rw [side_zero,side_unit]
    exact_mod_cast (update_upper 3 1 N (d N) arb false).trans (Nat.mul_le_mul_left _
      (levelCost_mono _ le_rfl (le_max_right _ _) (le_max_left _ _)))
  · have ht := tendsto_natCast_atTop_iff.mp (hm.tendsto zero_lt_one)
    have hp : PowerGrowth (fun N => ((M N/4:ℕ):ℝ)) 1 := by
      refine ⟨hm.upper.reduce (Eventually.of_forall fun _ => Nat.cast_le.mpr
        (Nat.div_le_self _ _)),hm.lower.transfer (show (0:ℝ)<8 by norm_num) ?_⟩
      filter_upwards [ht.eventually_ge_atTop 8] with N hN
      exact_mod_cast (show M N ≤ 8*(M N/4) by omega)
    have h := (weighted_growth zero_le_one zero_le_one zero_le_one).reindex
      (m:=fun N => M N/4) hp zero_lt_one
    rw [one_mul] at h
    apply h.lower.transfer (show (0:ℝ)<2 by norm_num)
    filter_upwards [ht.eventually_ge_atTop 8] with N hN
    have h₁ : M N ≤ N := min_le_right _ _
    have h₂ : M N ≤ d N := min_le_left _ _
    have hr := third_layer_lower (n:=M N/4) (m:=M N/4) (p:=M N/4) wilkie
      (by decide : 3 ≤ 3) (by omega : 1 ≤ N) (by decide) (by omega) (by omega)
      (update_mem 3 1 N (d N) arb false)
    simp only [weightedRank,side_unit]
    exact_mod_cast hr

end MatrixComplexity.TransformerCacheUpdates
