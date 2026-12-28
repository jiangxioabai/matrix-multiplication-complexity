import MatrixComplexityLean.CacheGrowth
import MatrixComplexityLean.CacheSecondTrace

/-! # Constant factors at every fixed width and depth -/
noncomputable section
namespace MatrixComplexity.TransformerCacheUpdates
open CircuitWork MatrixProductVerification Tame Functional Filter AsymptoticCosts DeltaRule

variable {k N d L : ℕ} {arb tc : Bool} {b : ℝ}

def fixedRate (L N k : ℕ) := if L ≤ 1 then k else if L = 2 then N*k else N*N

def baseFactor (d : ℕ) := d*(d*2)+d
def unitFactor (d : ℕ) := 5*d+2
def widthFactor (L d : ℕ) := depthFactor L * (baseFactor d + 2*unitFactor d)

theorem baseCost_bound (k d : ℕ) : baseCost k d ≤ baseFactor d*k := by
  unfold baseCost baseFactor
  apply le_trans (Nat.add_le_add_right (rectWork_le (naiveProvides k d d)) _)
  exact le_of_eq (by ring)

theorem blockCost_bound {u v : ℕ} (hv : 0 < v) (d : ℕ) :
    blockCost u v d ≤ unitFactor d*(u*v) := by
  have h := Nat.le_mul_of_pos_right u hv
  have hh := Nat.mul_le_mul_right d h
  unfold blockCost unitFactor
  nlinarith [rectWork_le (naiveProvides u d v),rectWork_le (naiveProvides u v d)]

theorem width_upper (L d : ℕ) (hk₀ : 0 < k) (hk : k ≤ N) (arb tc : Bool) :
    updateCost L k N d arb tc ≤ widthFactor L d * fixedRate L N k := by
  apply (update_upper _ _ _ _ _ _).trans
  rw [widthFactor,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have hN : 0 < N := hk₀.trans_le hk
  have h₁ : k ≤ N*k := Nat.le_mul_of_pos_left _ hN
  have h₂ : N*k ≤ N*N := Nat.mul_le_mul_left _ hk
  have h₃ : k ≤ fixedRate L N k := by unfold fixedRate; split_ifs <;> omega
  rw [Nat.add_mul]
  apply Nat.add_le_add ((baseCost_bound _ _).trans (Nat.mul_le_mul_left _ h₃))
  unfold fixedRate
  split
  · exact Nat.zero_le _
  split
  · have h := blockCost_bound (u:=k) hN d
    rw [Nat.mul_comm k N] at h
    have h' := blockCost_bound (u:=N) hk₀ d
    rw [Nat.mul_assoc]
    omega
  · rw [Nat.mul_assoc]
    exact (blockCost_bound hN d).trans (by omega)

/-- The constant-width lower bounds at depth at least two hold even if
arbitrarily many rational operations are allowed for free. -/
theorem width_trace_lower (hL : 2 ≤ L) (hd : 0 < d)
    (hk₀ : 0 < k) (hk : k ≤ N) (hN : 2 ≤ N) (arb tc : Bool) :
    fixedRate L N k ≤ 6 * updateCost L k N d arb tc := by
  have hu : UpdateBound L k N d arb tc (updateCost L k N d arb tc) := update_mem L k N d arb tc
  unfold fixedRate
  rw [if_neg (show ¬ L ≤ 1 by omega)]
  split
  · let m := min k (N/2)
    have h := depth_two_tc (m:=m) (n:=N-m) hL hd hk (min_le_left _ _)
      (by unfold m; omega) hu
    have h₁ : k ≤ 3*m := by unfold m; omega
    have h₂ : N ≤ 2*(N-m) := by unfold m; omega
    exact (Nat.mul_le_mul h₂ h₁).trans (by nlinarith)
  · have h := depth_three_tc (by omega) hd hk₀ hk hu
    have hn : N ≤ 2*(N-1) := by omega
    exact (Nat.mul_le_mul_left _ hn).trans (by nlinarith)

theorem width_work_lower (wilkie : Wilkie)
    (hL : 0 < L)
    (hd : 0 < d) (hk₀ : 0 < k) (hk : k ≤ N) (hN : 2 ≤ N) (arb : Bool) :
    fixedRate L N k ≤ 6 * updateCost L k N d arb false := by
  by_cases h : L ≤ 1
  · have h₁ := first_layer_lower wilkie hL hk (update_mem L k N d arb false)
    have h₂ := (rectRank_pairs hk₀ hd hd (rectRank_spec _ _ _).some).1
    rw [fixedRate,if_pos h]
    have := Nat.le_mul_of_pos_right k hd
    omega
  · exact width_trace_lower (by omega) hd hk₀ hk hN arb false

theorem fixed_rate_growth (L : ℕ) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    PowerGrowth (fun N => (fixedRate L N (side b N):ℝ)) (gamma L 0 b) := by
  have e : rankOmega b 0 0 = b := by simpa using omega_zero_third hb (le_refl 0)
  unfold gamma fixedRate
  rw [e,omega_zero_third zero_le_one hb,omega_zero_third zero_le_one zero_le_one,
    max_eq_right (by linarith : b ≤ 1+b),max_eq_right (by linarith : b ≤ (1:ℝ)+1)]
  by_cases hL : L ≤ 1
  · simpa only [if_pos hL] using side_growth hb
  by_cases h₂ : L = 2
  · simpa only [if_neg hL,if_pos h₂,Nat.cast_mul] using PowerGrowth.nat.mul (side_growth hb)
  · simpa only [if_neg hL,if_neg h₂,Nat.cast_mul] using PowerGrowth.nat.mul PowerGrowth.nat

/-- The cost of a single edit at d = N in the two shallow cases is
quadratic with no exponent slack. -/
theorem shallow_linear (wilkie : Wilkie)
    (hN : 1 ≤ N) (hL : 0 < L) (hL' : L ≤ 2) (arb : Bool) :
    N*N ≤ 2*updateCost L 1 N N arb false ∧
      updateCost L 1 N N arb false ≤ depthFactor L * 17 * (N*N) := by
  constructor
  · exact (rectRank_pairs (by decide : 0 < 1) hN hN (rectRank_spec _ _ _).some).2.1.trans
      (first_layer_lower wilkie hL hN (update_mem L 1 N N arb false))
  · apply (update_upper _ _ _ _ _ _).trans
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have hb := baseCost_bound 1 N
    have h₁ := blockCost_bound (u:=1) hN N
    have h₂ := blockCost_bound (u:=N) (by decide : 0 < 1) N
    unfold baseFactor at hb
    unfold unitFactor at h₁ h₂
    unfold levelCost
    split
    · nlinarith
    · rw [if_pos (show L = 2 by omega)]
      nlinarith

end MatrixComplexity.TransformerCacheUpdates
