import MatrixComplexityLean.MemoryCostUpper

/-! # A uniform lower estimate whenever the deficit crosses a power threshold -/

noncomputable section
namespace MatrixComplexity.MemoryRecomputationAttention

open CircuitWork ArithmeticInputCode MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler
open Set

variable {n d q : ℕ}

open CircuitWork AsymptoticCosts DeltaRule Functional Filter
open scoped Topology
variable {a b x y : ℝ} {M : ℕ → ℕ}

theorem finite_lift (ha : 0 < a) (b : ℝ)
    {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N^2)
    (hk : 0 < deficit N (M N))
    (hu : (1+Nat.log 2 N)*side b m ≤ deficit N (M N)) :
    weightedRank b a b m ≤ (repetitions (N^2) : ℝ) * (2*cost a M N)^2 := by
  obtain ⟨W,hw,⟨D⟩⟩ := work_projection hN (side_pos a hN) (M N)
  obtain ⟨h,hh,he,hle,hr⟩ := projection_amplification W hk hw D
  have hH : h ≤ N^2 := hle.trans ((Nat.sub_le _ _).trans (by
    rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  have h1 := (Nat.mul_le_mul_right h (Nat.add_le_add_left
    (Nat.log_mono_right (b := 2) (Nat.sub_le N 1)) 1))
  have hlo := Nat.le_of_mul_le_mul_left (hu.trans (he.trans h1)) (by omega)
  have ha' : side a m ≤ (side a N)^2 := by
    apply Nat.ceil_le.mpr
    have h1 : (m:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast hm
    refine (Real.rpow_le_rpow (by positivity) h1 ha.le).trans ?_
    rw [← Real.rpow_pow_comm (Nat.cast_nonneg _) a 2,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (side_ge _ _) _
  have he' := (rectRank_mono hlo ha' hlo).trans (hr.trans (Nat.mul_le_mul_right _
    (repeat_mono hh hH)))
  unfold cost weightedRank
  exact_mod_cast he'

theorem scaled_power (hx : 0 < x) :
    PowerGrowth (fun n : ℕ => (⌊(n:ℝ)^x⌋₊:ℝ)) x := by
  have h := PowerGrowth.nat.rpow x
  rw [one_mul] at h
  apply h.floor
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact Real.one_le_rpow (by exact_mod_cast hn) hx.le

theorem cost_threshold (ha : 0 < a) (hb : 0 < b)
    (M : ℕ → ℕ) (hx : x < rankOmega b a b) :
    ∃ c, 0 < c ∧ c < b ∧
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^c ≤ effective M n → (n:ℝ)^x ≤ cost a M n := by
  let r := rankOmega b a b
  have hr : 0 < r := (show 0 < b+a by positivity).trans_le (omega_pairs hb.le ha.le hb.le).1
  have hx' : (2*x)/r < 2 := (div_lt_iff₀ hr).mpr (by change x < r at hx; linarith)
  obtain ⟨y,hy,hy'⟩ := exists_between (max_lt (by norm_num : (0:ℝ) < 2) hx')
  obtain ⟨hy0,hyr⟩ := max_lt_iff.mp hy
  have h1 := (div_lt_iff₀ hr).mp hyr
  obtain ⟨c,hc,hc'⟩ := exists_between (show y*b/2 < b by nlinarith)
  have hc0 : 0 < c := lt_trans (by positivity) hc
  refine ⟨c,hc0,hc',?_⟩
  let m (n : ℕ) := ⌊(n:ℝ)^y⌋₊
  have hg : PowerGrowth (fun n => (m n:ℝ)) y := scaled_power hy0
  have hw := (weighted_growth hb.le ha.le hb.le).reindex hg hy0
  have hi := (side_growth hb.le).reindex hg hy0
  have hsmall := dyadic_upper.mul hi.upper (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  have hbound := eventually_power_le hsmall (show 0+y*b < c*(2:ℝ) by linarith)
  have he := PowerGrowth.nat.rpow x
  rw [one_mul] at he
  have hbase := he.scale (by norm_num : (0:ℝ)<2)
  have hsmall' := repeat_upper.mul (hbase.pow 2).upper
    (Eventually.of_forall fun _ => sq_nonneg _)
  have hlarge := growth_dominates hsmall' hw.lower
    (show 0 + x*(↑(2:ℕ):ℝ) < y * rankOmega b a b by push_cast; change _ < y*r; linarith)
  filter_upwards [hbound,hlarge,eventually_ge_atTop 2] with n hU hL hn
  intro hf
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hm : m n ≤ n^2 := Nat.floor_le_of_le (by
    rw [Nat.cast_pow,← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hn'.le hy'.le)
  have hpos : 1 < effective M n := (Real.one_lt_rpow hn' hc0).trans_le hf
  have hk : 1 < deficit n (M n) := by
    have h2 : (1:ℝ) < (effective M n)^2 := by nlinarith
    rw [effective_sq] at h2
    have h3 : 1 < max 1 (deficit n (M n)) := by exact_mod_cast h2
    omega
  have hu : (1+Nat.log 2 n)*side b (m n) ≤ deficit n (M n) := by
    rw [Real.rpow_mul (by positivity),Real.rpow_two] at hU
    have h4 := hU.trans (pow_le_pow_left₀ (by positivity) hf 2)
    rw [effective_sq,max_eq_right hk.le] at h4
    exact_mod_cast h4
  have hh := hL.trans (finite_lift ha b (by omega : 1 ≤ n) hm (by omega) hu)
  have hp : 0 < (repetitions (n^2):ℝ) := by
    have hhn : 1 ≤ ((n^2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n^2 by nlinarith)
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by nlinarith))))
  have ht := le_of_mul_le_mul_left hh hp
  have hcp : 0 ≤ cost a M n := Nat.cast_nonneg _
  nlinarith [Real.rpow_pos_of_pos (zero_lt_one.trans hn') x]

end MatrixComplexity.MemoryRecomputationAttention
