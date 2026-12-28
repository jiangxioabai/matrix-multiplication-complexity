import MatrixComplexityLean.HigherStrassenRates

/-! # Rectangular costs along arbitrary subpower perturbations -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open DeltaRule AsymptoticCosts
variable {a b c e r : ℝ} {M P N D : ℕ → ℕ}

def Growth (M : ℕ → ℕ) (a : ℝ) := PowerGrowth (fun n => (M n:ℝ)) a

theorem Growth.mul (h : Growth M a) (g : Growth N b) :
    Growth (fun n => M n * N n) (a+b) := by
  simpa [Growth] using PowerGrowth.mul h g

theorem Growth.upper (h : Growth M a) : NatUpper M a := PowerGrowth.upper h

theorem Growth.nat : Growth (fun n => n) 1 := PowerGrowth.nat

theorem Growth.max (h : Growth M a) (g : Growth N a) :
    Growth (fun n => max (M n) (N n)) a := by
  simpa [Growth] using PowerGrowth.max h g

theorem Growth.extend (h : Growth M a) (ha : 0 < a) :
    ∃ T, Growth T 1 ∧ ∀ n, M n ≤ side a (T n) := by
  have hs := PowerGrowth.rpow h a⁻¹
  rw [mul_inv_cancel₀ ha.ne'] at hs
  refine ⟨fun n => ⌈(M n:ℝ)^a⁻¹⌉₊,hs.ceil
    ((hs.tendsto zero_lt_one).eventually (eventually_ge_atTop 1)),fun n => ?_⟩
  have hd := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg (M n)) a⁻¹)
    (Nat.le_ceil _) ha.le
  rw [← Real.rpow_mul (Nat.cast_nonneg _),inv_mul_cancel₀ ha.ne',Real.rpow_one] at hd
  exact_mod_cast hd.trans (side_ge _ _)

theorem side_mono (ha : 0 ≤ a) (h : n ≤ m) : side a n ≤ side a m :=
  Nat.ceil_mono (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) ha)

theorem variable_work (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : Growth M a) (hp : Growth P b) (hn : Growth N c) :
    NatUpper (fun n => rectWork (M n) (P n) (N n)) (rankOmega a b c) := by
  obtain ⟨T,ht,h₁⟩ := hm.extend ha
  obtain ⟨R,hr,h₂⟩ := hp.extend hb
  obtain ⟨S,hs,h₃⟩ := hn.extend hc
  have hw := (weighted_work_upper ha.le hb.le hc.le).reindex
    (m:=fun n => max (T n) (max (R n) (S n))) (ht.max (hr.max hs)) zero_lt_one
  rw [one_mul] at hw
  apply Admissible.reduce hw
  filter_upwards with n
  unfold weightedWork
  exact Nat.cast_le.mpr (rectWork_mono ((h₁ n).trans (side_mono ha.le (le_max_left _ _)))
    ((h₂ n).trans (side_mono hb.le (le_max_of_le_right (le_max_left _ _))))
    ((h₃ n).trans (side_mono hc.le (le_max_of_le_right (le_max_right _ _)))))

def splitCount (e : ℝ) (n : ℕ) := ⌈(n:ℝ) / side e n⌉₊

theorem split_growth (he : 0 ≤ e) (he' : e < 1) : Growth (splitCount e) (1-e) := by
  have h := PowerGrowth.nat.div (side_growth he)
  exact h.ceil ((h.tendsto (sub_pos.mpr he')).eventually (eventually_ge_atTop 1))

theorem split_ge (e : ℝ) (hn : 0 < n) : n ≤ side e n * splitCount e n := by
  have hh : 0 < (side e n:ℝ) := (Real.rpow_pos_of_pos (by exact_mod_cast hn) e).trans_le
    (side_ge _ _)
  exact_mod_cast (div_le_iff₀' hh).mp (Nat.le_ceil ((n:ℝ) / side e n))

end MatrixComplexity.TensorAttention
