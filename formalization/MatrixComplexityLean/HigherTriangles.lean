import MatrixComplexityLean.HigherHeights
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! # Induced disjoint triangles from the Behrend bound -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open AsymptoticCosts DeltaRule Real

structure Triangles (m d : ℕ) where
  i : Fin d → Fin m
  p : Fin d → Fin m
  r : Fin d → Fin m
  exactness : ∀ a b c, p a = p b → r b = r c → i c = i a → a = b ∧ b = c

theorem behrend_triangles (hd : d ≤ n * rothNumberNat n) :
    Nonempty (Triangles (3*n) d) := by
  obtain ⟨s,hs,hc,hf⟩ := rothNumberNat_spec n
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin d) ≤ Fintype.card (Fin n × ↥s) by simpa [hc] using hd)
  let x (l : Fin d) := (f l).1.val
  let u (l : Fin d) := (f l).2.val
  have hx (l) : x l < n := (f l).1.isLt
  have hu (l) : u l < n := Finset.mem_range.mp (hs (f l).2.property)
  have eq {a b} (h : x a = x b) (g : u a = u b) : a = b :=
    f.injective (Prod.ext (Fin.ext h) (Subtype.ext g))
  refine ⟨fun l => ⟨x l,by have := hx l; omega⟩,
    fun l => ⟨x l + u l,by have := hx l; have := hu l; omega⟩,
    fun l => ⟨x l + 2*u l,by have := hx l; have := hu l; omega⟩,?_⟩
  intro a b c h g t
  replace h := congrArg Fin.val h
  replace g := congrArg Fin.val g
  replace t := congrArg Fin.val t
  dsimp at h g t
  have he : u a + u b = u c + u c := by omega
  have hh : u a = u b := threeAPFree_iff_eq_right.mp hf
    (f a).2.property (f c).2.property (f b).2.property he
  exact ⟨eq (by omega) hh,eq (by omega) (by omega)⟩

def overhead (n : ℕ) := exp (4 * √(log (n:ℝ)))

theorem overhead_growth : PowerGrowth overhead 0 := by
  apply grow_log (Eventually.of_forall fun _ => exp_pos _)
  have ht := (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).inv_tendsto_atTop
  have hu := ht.const_mul 4
  rw [mul_zero] at hu
  apply hu.congr'
  filter_upwards [eventually_cast_one_lt] with n hn
  dsimp [overhead]
  rw [log_exp,← div_eq_mul_inv]
  have hs := Real.sqrt_pos.mpr (log_pos hn)
  field_simp
  rw [Real.sq_sqrt (log_pos hn).le, div_self (log_pos hn).ne']

def behrendSide (a : ℝ) (n : ℕ) := side (a/2) n * ⌈overhead n⌉₊

theorem behrend_growth {a : ℝ} (ha : 0 < a) :
    PowerGrowth (fun n => (behrendSide a n:ℝ)) (a/2) := by
  have hu := overhead_growth.ceil (Eventually.of_forall fun n =>
    Real.one_le_exp_iff.mpr (show 0 ≤ 4 * √(log (n:ℝ)) by positivity))
  simpa [behrendSide] using (side_growth (half_pos ha).le).mul hu

theorem behrend_large {a : ℝ} (ha : 0 < a) (hal : a ≤ 1) :
    ∀ᶠ n in atTop, side a n ≤ behrendSide a n * rothNumberNat (behrendSide a n) := by
  filter_upwards [eventually_cast_one_lt,
    eventually_le_rpow_of_admissible (behrend_growth ha).upper
      (show (0:ℝ) < 1-a/2 by linarith)] with n hn hm
  let k := behrendSide a n
  rw [add_sub_cancel,Real.rpow_one] at hm
  have hn' : 0 < (n:ℝ) := by linarith
  have hd : (n:ℝ)^(a/2) * overhead n ≤ (k:ℝ) := by
    unfold k behrendSide side
    rw [Nat.cast_mul]
    exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (exp_pos _).le (by positivity)
  have hp : 0 < (k:ℝ) := (mul_pos (Real.rpow_pos_of_pos hn' _) (exp_pos _)).trans_le hd
  have hk : (n:ℝ)^(a/2) ≤ k := by
    apply le_trans _ hd
    have hc : 1 ≤ overhead n := Real.one_le_exp_iff.mpr (by positivity)
    exact le_mul_of_one_le_right (by positivity) hc
  have hs : (n:ℝ)^(a/2) ≤ rothNumberNat k := by
    apply le_trans _ (Behrend.roth_lower_bound (N := k))
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    apply le_trans _ hd
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (log_le_log hp hm)) (by norm_num)))
        (by positivity)
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul,show (n:ℝ)^a = (n:ℝ)^(a/2) * (n:ℝ)^(a/2) by
    rw [← Real.rpow_add hn',add_halves]]
  exact mul_le_mul hk hs (by positivity) hp.le

theorem lemma_4_3 {a : ℝ} (ha : 0 < a) (hal : a ≤ 1) :
    ∃ M : ℕ → ℕ, PowerGrowth (fun n => (M n:ℝ)) (a/2) ∧
      ∀ᶠ n in atTop, Nonempty (Triangles (M n) (side a n)) := by
  refine ⟨fun n => 3*behrendSide a n,?_,(behrend_large ha hal).mono fun _ h => behrend_triangles h⟩
  simpa using (behrend_growth ha).scale (show (0:ℝ)<3 by norm_num)

end MatrixComplexity.TensorAttention
