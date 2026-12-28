import MatrixComplexityLean.SeedStrip

/-! # Taylor remainders at nonuniform scales -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Arcs
open Asymptotics
variable [Fintype I] [Fintype J]

variable {N : ℕ} {P : Series} {f g : Plane → ℝ} {F G : ℝ → ℝ}

theorem strip_size {R : ℝ} (hR : 0 < R) {t s : ℝ} (ht : 0 < t ∧ t ≤ 1)
    (hs : |s| ≤ R*t^a) :
    ‖((t^b,s):Plane)‖ ≤ (R+1)*t^(min a b) := by
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (pow_pos ht.1 _)]
  constructor
  · have he := pow_le_pow_of_le_one ht.1.le ht.2 (min_le_right a b)
    apply he.trans
    exact le_mul_of_one_le_left (pow_nonneg ht.1.le _) (by linarith)
  exact hs.trans (mul_le_mul (by linarith) (pow_le_pow_of_le_one ht.1.le ht.2 (min_le_left a b))
    (pow_nonneg ht.1.le _) (by linarith))

theorem strip_outer {D : Plane → Prop} (h : ∀ᶠ z in 𝓝 0, D z)
    (ha : 0 < a) (hb : 0 < b) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ t in puncture, ∀ s, |s| ≤ R*t^a → D (t^b,s) := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
  have ht : Tendsto (fun t : ℝ => (R+1)*t^(min a b)) puncture (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp (pow_start (lt_min ha hb))).1.const_mul (R+1)
  filter_upwards [eventually_between,ht.eventually (gt_mem_nhds hε)] with t ht hv s hs
  apply he
  rw [Metric.mem_ball,dist_zero_right]
  exact (strip_size hR ht hs).trans_lt hv

theorem error_size (h : HasFPowerSeriesAt f P 0) (ha : 0 < a) (hb : 0 < b)
    (hm : k ≤ min a b * N) :
    Uniform a b k (fun z => f z-poly P N z.1 z.2) := by
  intro R hR
  obtain ⟨C,hc,he⟩ := (h.isBigO_sub_partialSum_pow N).exists_pos
  refine ⟨C*(R+1)^N,by positivity,?_⟩
  filter_upwards [eventually_between,strip_outer he.bound ha hb hR] with t ht he s hs
  have hh := he s hs
  rw [zero_add,part,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg ((t^b,s) : Plane)) N)] at hh
  refine hh.trans ?_
  have hg := pow_le_pow_left₀ (norm_nonneg _) (strip_size (b:=b) hR ht hs) N
  rw [mul_pow,← pow_mul] at hg
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ht.1.le ht.2 hm) (by positivity))) hc.le

end Arcs

end MatrixComplexity.LimitedRandomness
