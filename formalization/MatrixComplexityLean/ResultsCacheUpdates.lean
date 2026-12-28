import MatrixComplexityLean.CacheFixedWidth

/-!
# Exact Transformer Cache Updates Are as Hard as Matrix Multiplication

The flag arb selects the worst case over all known placements or just
the first k positions. The last flag in updateCost selects exp/log count
(true) or total work (false).
-/
noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates
open CircuitWork MatrixProductVerification Tame Functional Filter AsymptoticCosts DeltaRule

variable {n m p N d L k : ℕ} {a b : ℝ}

/-- Theorem 1.1, arbitrary finite sizes. See third_block_obstruction
for the stronger assertion with only the designated scalar input and
output block. -/
theorem third_cache_rank (wilkie : Wilkie)
    (hN : 1+m+n ≤ N) (hd : p+4 ≤ d) :
    rectRank n m p ≤ 2 * updateCost 3 1 N d false false :=
  third_layer_lower wilkie le_rfl (by omega) (by decide) hN hd
    (update_mem _ _ _ _ _ _)

/-- Table 1, all constant widths. The constants are uniform in N and k. -/
theorem fixed_width (wilkie : Wilkie)
    (hL : 0 < L)
    (hd : 0 < d) (hk₀ : 0 < k) (hk : k ≤ N) (hN : 2 ≤ N) (arb : Bool) :
    0 < widthFactor L d ∧
    fixedRate L N k ≤ 6 * updateCost L k N d arb false ∧
    updateCost L k N d arb false ≤ widthFactor L d * fixedRate L N k ∧
    (2 ≤ L → fixedRate L N k ≤ 6 * updateCost L k N d arb true ∧
      updateCost L k N d arb true ≤ widthFactor L d * fixedRate L N k) := by
  refine ⟨?_,width_work_lower wilkie hL hd hk₀ hk hN arb,
    width_upper L d hk₀ hk arb false,fun h => ⟨width_trace_lower h hd hk₀ hk hN arb true,
      width_upper L d hk₀ hk arb true⟩⟩
  unfold widthFactor depthFactor baseFactor unitFactor
  positivity

/-- Theorem 1.2. The exponent in gamma has the three branches in Table 1.
PowerGrowth is equivalent to an exponent with a literal o(1) error. -/
theorem update_hierarchy (wilkie : Wilkie)
    (hL : 0 < L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1) (arb : Bool) :
    PowerGrowth (work L a b arb) (gamma L a b) := by
  rcases ha.eq_or_lt with h|h
  · subst a
    refine ⟨growth_upper hL le_rfl hb arb,?_⟩
    apply (fixed_rate_growth L hb hb').lower.transfer (show (0:ℝ) < 6 by norm_num)
    filter_upwards [eventually_ge_atTop (2:ℕ)] with N hn
    unfold work
    rw [side_zero]
    exact_mod_cast width_work_lower wilkie hL (by decide : 0 < 1)
      (side_pos b (by omega)) (edits_le hb' (by omega)) hn arb
  · exact growing_width wilkie hL h hb hb' arb

theorem single_edit (ha : 0 ≤ a) :
    gamma 1 a 0 = 2*a ∧ gamma 2 a 0 = max (2*a) (1+a) ∧
    ∀ L, 3 ≤ L → gamma L a 0 = max (2*a) (rankOmega 1 1 a) := by
  have h₁ : rankOmega 0 a a = 2*a := by
    rw [rankOmega_rotate,omega_zero_third ha ha,two_mul]
  have h₂ : rankOmega 1 0 a = 1+a := by
    rw [rankOmega_rotate,rankOmega_rotate,omega_zero_third ha zero_le_one,add_comm]
  refine ⟨by simp [gamma,h₁],by simp [gamma,h₁,h₂],fun L hL => ?_⟩
  simp [gamma,h₁,show ¬ L ≤ 1 by omega,show L ≠ 2 by omega]

theorem short_width_deep (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hL : 3 ≤ L) : gamma L a b = rankOmega 1 1 a := by
  have h : rankOmega b a a ≤ rankOmega 1 1 a := by
    apply omega_le_of_upper
    apply (weighted_upper zero_le_one zero_le_one ha).reduce
    filter_upwards [eventually_ge_atTop 1] with N hn
    unfold weightedRank
    rw [side_unit]
    exact Nat.cast_le.mpr (rectRank_mono (edits_le hb' hn) (edits_le ha' hn) le_rfl)
  simp [gamma,show ¬ L ≤ 1 by omega,show L ≠ 2 by omega,max_eq_right h]

def RectangularFormula : Prop :=
  ∀ a : ℝ, 0 ≤ a → (a ≤ 1/2 → rankOmega 1 1 a = 2) ∧
    (1/2 ≤ a → rankOmega 1 1 a = 1+a+1/(4*a))

def threshold := (1+Real.sqrt 2)/2

def singleCurve (a : ℝ) := if a ≤ 1/2 then 2 else
  if a ≤ threshold then 1+a+1/(4*a) else 2*a

theorem single_curve_eq (formula : RectangularFormula) (ha : 0 ≤ a) :
    max (2*a) (rankOmega 1 1 a) = singleCurve a := by
  obtain ⟨hl,hr⟩ := formula a ha
  unfold singleCurve
  split
  · rename_i h
    rw [hl h,max_eq_right (by linarith)]
  rename_i h
  rw [hr (by linarith)]
  have hp : 0 < 4*a := by linarith
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg 2
  split
  · rename_i ht
    unfold threshold at ht
    apply max_eq_right
    rw [← sub_le_iff_le_add',le_div_iff₀ hp]
    nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ 2*a-1)
      (by linarith : 2*a-1 ≤ Real.sqrt 2)]
  · rename_i ht
    unfold threshold at ht
    apply max_eq_left
    rw [← le_sub_iff_add_le',div_le_iff₀ hp]
    nlinarith [mul_self_le_mul_self hn (by linarith : Real.sqrt 2 ≤ 2*a-1)]

/-- Corollary 5.2. Only this specialization assumes the announced
numerical rectangular formula. -/
theorem single_edit_curve (wilkie : Wilkie)
    (formula : RectangularFormula) (hL : 3 ≤ L) (ha : 0 ≤ a) (arb : Bool) :
    PowerGrowth (fun N => (updateCost L 1 N (side a N) arb false:ℝ)) (singleCurve a) := by
  have h := update_hierarchy wilkie (by omega : 0 < L) ha (le_refl 0) zero_le_one arb
  rw [(single_edit ha).2.2 L hL,single_curve_eq formula ha] at h
  rw [show work L a 0 arb = (fun N => (updateCost L 1 N (side a N) arb false:ℝ))
    from funext fun N => by simp [work]] at h
  exact h

end MatrixComplexity.TransformerCacheUpdates
