import MatrixComplexityLean.HigherModes
import MatrixComplexityLean.HigherStrassenRates

/-! # Inverting partition growth and adding weights on logarithmic scales -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open AsymptoticCosts Real

variable {κ b e : ℝ} {M H E : ℕ → ℕ}

/-- Logarithmic Hardy–Ramanujan asymptotic, with an unspecified positive constant. -/
def PartitionLaw (κ : ℝ) := 0 < κ ∧
  Tendsto (fun t : ℕ => log (partitions t) / √(t:ℝ)) atTop (𝓝 κ)

theorem part_pos (n : ℕ) : 0 < partitions n :=
  Fintype.card_pos_iff.mpr ⟨Nat.Partition.indiscrete n⟩

theorem part_diverge (hr : PartitionLaw κ) : Tendsto partitions atTop atTop := by
  have ht : Tendsto (fun t : ℕ => √(t:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop.2
  intro k
  filter_upwards [hr.2.eventually (lt_mem_nhds (show κ/2 < κ by linarith [hr.1])),
    ht.eventually (eventually_ge_atTop (log (k+1:ℝ)/(κ/2))),eventually_ge_atTop (1:ℕ)]
    with n h h' hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : log ((k:ℝ)+1) < log (partitions n) :=
    ((div_le_iff₀' (half_pos hr.1)).mp h').trans_lt ((lt_div_iff₀ (by positivity)).mp h)
  have he := (Real.log_lt_log_iff (by positivity) (by exact_mod_cast part_pos n)).mp hp
  exact_mod_cast (show (k:ℝ) ≤ partitions n by linarith)

theorem eventually_cast_one_lt : ∀ᶠ n : ℕ in atTop, 1 < (n:ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop 1)

theorem grow_log {f : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0 < f n)
    (h : Tendsto (fun n : ℕ => log (f n) / log (n:ℝ)) atTop (𝓝 b)) :
    PowerGrowth f b := by
  refine PowerGrowth.iff_error.mpr ⟨fun n => log (f n) / log (n:ℝ) - b,
    by simpa using h.sub_const b,?_⟩
  filter_upwards [hp,eventually_cast_one_lt] with n hn ht
  rw [add_sub_cancel,Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ (Real.log_pos ht).ne',
    Real.exp_log hn]

def Height (H : ℕ → ℕ) (κ b : ℝ) :=
  Tendsto H atTop atTop ∧
    Tendsto (fun n : ℕ => √(H n:ℝ) / log (n:ℝ)) atTop (𝓝 (b/κ))

theorem inverse_height (hr : PartitionLaw κ) (hb : 0 < b)
    (h : PowerGrowth (fun n => (M n:ℝ)) b) :
    ∃ H, (∀ n, M n ≤ partitions (H n)) ∧ Height H κ b := by
  classical
  have hu (n : ℕ) : ∃ k, M n ≤ partitions k :=
    ((part_diverge hr).eventually (eventually_ge_atTop (M n))).exists
  let T (n : ℕ) := Nat.find (hu n)
  have hv (n : ℕ) : M n ≤ partitions (T n) := Nat.find_spec (hu n)
  have ht : Tendsto T atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [(h.tendsto hb).eventually (eventually_gt_atTop (partitions k:ℝ))] with n hn
    have hh : partitions k < M n := by exact_mod_cast hn
    exact le_of_not_gt fun hk => (hh.trans_le (hv n)).not_ge (partitions_mono hk.le)
  let P := fun n => T n - 1
  have hp : Tendsto P atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [ht.eventually (eventually_ge_atTop (k+1))] with n hn
    unfold P
    omega
  have hx := tendsto_logRatio_of_upper_lower h.upper h.lower
  have hy := hx.div (hr.2.comp ht) hr.1.ne'
  have hz := hx.div (hr.2.comp hp) hr.1.ne'
  have hw : Tendsto (fun n : ℕ => (log (n:ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  refine ⟨T,hv,ht,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hy (show Tendsto _ _ (𝓝 (b/κ)) from
    by simpa only [add_zero] using hz.add hw)
  · filter_upwards [eventually_cast_one_lt,h.pos,
      (hr.2.comp ht).eventually (lt_mem_nhds hr.1),ht.eventually (eventually_ge_atTop 1)]
      with n hn hm hu' ht'
    have hh : 0 < (T n:ℝ) := by exact_mod_cast ht'
    have hd := hu'
    dsimp only [Pi.div_apply,Function.comp_apply] at hd ⊢
    rw [div_le_iff₀ hd,div_mul_div_comm, mul_comm (√_),mul_div_mul_right _
      _ (Real.sqrt_pos.mpr hh).ne']
    exact div_le_div_of_nonneg_right (log_le_log hm (by exact_mod_cast hv n)) (log_pos hn).le
  · filter_upwards [eventually_cast_one_lt,
      (hr.2.comp hp).eventually (lt_mem_nhds hr.1),hp.eventually (eventually_ge_atTop 1)]
      with n hn hu' hp'
    have hh : 0 < (P n:ℝ) := by exact_mod_cast hp'
    have hd := hu'
    have hl : P n < T n := by unfold P at *; omega
    have hh' : partitions (P n) < M n := lt_of_not_ge (Nat.find_min (hu n) hl)
    dsimp only [Pi.div_apply,Function.comp_apply] at hd ⊢
    have hb' : √(T n:ℝ) ≤ √(P n:ℝ)+1 := by
      have he : (T n:ℝ) = (P n:ℝ)+1 := by exact_mod_cast (show T n = P n+1 by unfold P at *; omega)
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by positivity, by nlinarith [Real.sq_sqrt hh.le,Real.sqrt_nonneg (P n:ℝ)]⟩
    apply (div_le_div_of_nonneg_right hb' (log_pos hn).le).trans
    rw [add_div, one_div]
    apply add_le_add_left
    rw [le_div_iff₀ hd,div_mul_div_comm,mul_comm (√_), mul_div_mul_right _
      _ (Real.sqrt_pos.mpr hh).ne']
    exact div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast part_pos (P n))
      (by exact_mod_cast hh'.le)) (log_pos hn).le

theorem Height.combine (hr : PartitionLaw κ) (h : Height H κ b)
    (g : Height E κ e) : Height (fun n => E n + H n) κ (√(b^2+e^2)) := by
  refine ⟨tendsto_atTop_mono (fun n => Nat.le_add_left (H n) _) h.1,?_⟩
  have hl := ((h.2.pow 2).add (g.2.pow 2)).sqrt
  rw [div_pow,div_pow,← add_div, Real.sqrt_div (by positivity),
      Real.sqrt_sq hr.1.le] at hl
  apply hl.congr'
  filter_upwards [eventually_cast_one_lt] with n hn
  rw [div_pow,div_pow,Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    ← add_div,Real.sqrt_div (by positivity),Real.sqrt_sq (log_pos hn).le,Nat.cast_add,add_comm]

theorem Height.partition_growth (hr : PartitionLaw κ) (h : Height H κ b) :
    PowerGrowth (fun n => (partitions (H n):ℝ)) b := by
  apply grow_log (Eventually.of_forall fun n => by exact_mod_cast part_pos (H n))
  have hl := (hr.2.comp h.1).mul h.2
  rw [mul_div_cancel₀ _ hr.1.ne'] at hl
  apply hl.congr'
  filter_upwards [h.1.eventually (eventually_ge_atTop 1)] with n hn
  dsimp only [Function.comp_apply]
  rw [div_mul_div_cancel₀ (Real.sqrt_pos.mpr (show 0 < (H n:ℝ) by exact_mod_cast hn)).ne']

theorem Height.small (h : Height H κ b) : NatUpper H 0 := by
  intro ε he
  let c := |b/κ|+1
  refine ⟨c^2,by unfold c; positivity,?_⟩
  have hl := h.2.eventually (gt_mem_nhds (lt_add_one (b/κ)))
  filter_upwards [hl,eventually_cast_one_lt,eventually_log_pow_bound he
    zero_lt_one 2] with n hh hn hu
  have h' : √(H n:ℝ) ≤ c * log (n:ℝ) :=
    (div_le_iff₀ (log_pos hn)).mp (hh.le.trans (add_le_add_left (le_abs_self _) _))
  rw [one_mul] at hu
  rw [zero_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (sq_nonneg c))
  rw [← mul_pow, ← Real.sq_sqrt (Nat.cast_nonneg (H n))]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h' _

theorem asymptotic_crossing (modes : GradedModes) (hr : PartitionLaw κ)
    (hb : 0 < b) (he : 0 < e)
    (h : PowerGrowth (fun n => (M n:ℝ)) b)
    {J : ℕ → ℕ} (g : PowerGrowth (fun n => (J n:ℝ)) e) :
    ∃ L : ℕ → ℕ, (∀ n, Nonempty (Crossing (M n) (J n) (L n))) ∧
      PowerGrowth (fun n => (L n:ℝ)) (√(b^2+e^2)) := by
  obtain ⟨H,hm,hh⟩ := inverse_height hr hb h
  obtain ⟨E,hj,ht⟩ := inverse_height hr he g
  refine ⟨fun n => modeCount (E n) (H n),fun n => lemma_4_1 modes (hm n) (hj n),?_⟩
  have hw := hh.combine hr ht
  have hp := hw.partition_growth hr
  have hu : NatUpper (fun n => partitions (E n+H n)) (√(b^2+e^2)) := hp.upper
  refine ⟨?_,?_⟩
  · exact ((hw.small.scale 2).add (.const 1)).pre
      (((hh.small.scale 2).add (.const 1)).pre hu)
  · intro δ hd
    filter_upwards [hp.lower δ hd] with n hn
    apply hn.trans
    exact_mod_cast (show partitions (E n+H n) ≤ modeCount (E n) (H n) from
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos (2*H n))).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos (2*(E n+H n)))))

end MatrixComplexity.TensorAttention
