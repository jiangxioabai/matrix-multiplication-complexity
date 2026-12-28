import MatrixComplexityLean.TopMoments

/-! # Bounding every nonzero squared distance from a single nonzero minor -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open Matrix Finset

theorem prod_up {k : ℕ} (s : Finset (Fin k)) (f : Fin k → ℝ) {b : ℝ} (hb : 1 ≤ b)
    (hp : ∀ i, 0 ≤ f i) (hf : ∀ i, f i ≤ b) : ∏ i ∈ s, f i ≤ b^k := by
  have he : s.card ≤ k := by simpa using card_le_univ s
  apply le_trans (prod_le_prod₀ (fun i _ => hp i) (fun i _ => hf i))
  rw [prod_const]
  exact pow_le_pow_right₀ hb he

theorem prod_single_up {k : ℕ} (s : Finset (Fin k)) (f : Fin k → ℝ) {b : ℝ} (hb : 1 ≤ b)
    (hp : ∀ i, 0 ≤ f i) (hf : ∀ i, f i ≤ b) {i} (hi : i ∈ s) :
    ∏ j ∈ s, f j ≤ f i * b^k := by
  rw [← mul_prod_erase _ _ hi]
  exact mul_le_mul_of_nonneg_left (prod_up _ f hb hp hf) (hp _)

def heightBound (z : Data I) := 4*(1+∑ i, z i ^ 2)

theorem height_one (z : Data I) : 1 ≤ heightBound z := by
  unfold heightBound
  have h : 0 ≤ ∑ i, z i ^ 2 := by positivity
  linarith

theorem node_gap (z : Data I) (i j : Fin (distinct z)) :
    (node z j - node z i)^2 ≤ heightBound z := by
  have ub (i : Fin (distinct z)) : node z i ^ 2 ≤ ∑ a, z a ^ 2 := by
    obtain ⟨a,ha⟩ := node_onto z i
    rw [← ha,node_index]
    exact single_le_sum (f := fun a => z a ^ 2) (fun a _ => sq_nonneg _) (mem_univ _)
  unfold heightBound
  nlinarith [ub i,ub j,sq_nonneg (node z j + node z i)]

theorem vdm_up (z : Data I) {i j : Fin (distinct z)} (h : i < j) :
    (vandermonde (node z)).det ^ 2 ≤ (node z j - node z i)^2 *
      (heightBound z ^ distinct z) * (heightBound z ^ distinct z) ^ distinct z := by
  rw [det_vandermonde,← Finset.prod_pow]
  simp_rw [← Finset.prod_pow]
  have h0 := height_one z
  let g (i : Fin (distinct z)) := ∏ j ∈ Ioi i, (node z j - node z i)^2
  have hp (i) : 0 ≤ g i := prod_nonneg fun _ _ => sq_nonneg _
  have hu (i) : g i ≤ heightBound z ^ distinct z :=
    prod_up _ _ h0 (fun _ => sq_nonneg _) (node_gap z i)
  have hh := prod_single_up univ g (one_le_pow₀ h0) hp hu (mem_univ i)
  exact hh.trans (mul_le_mul_of_nonneg_right
    (prod_single_up _ _ h0 (fun _ => sq_nonneg _) (node_gap z i) (mem_Ioi.mpr h))
    (by have := height_one z; positivity))

def mag (z : Data I) (k : ℕ) :=
  ((Fintype.card I : ℝ) + 1)^k * (heightBound z ^ k) * (heightBound z ^ k)^k

theorem mag_pos (z : Data I) (k : ℕ) : 0 < mag z k := by
  have h : 0 < heightBound z := zero_lt_one.trans_le (height_one z)
  unfold mag
  positivity

theorem gap_bound (z : Data I) :
    0 < (moments z (distinct z)).det ∧
    ∀ i j, z i ≠ z j → (moments z (distinct z)).det ≤ (z i - z j)^2 * mag z (distinct z) := by
  rw [moments_last]
  have hp := prod_pos (s := univ) (f := mult z) (fun i _ => (mult_bd z i).1)
  refine ⟨mul_pos hp (sq_pos_of_ne_zero (det_vandermonde_ne_zero_iff.mpr (node_inj z))),?_⟩
  intro i j hij
  have hv : (vandermonde (node z)).det ^ 2 ≤ (z i - z j)^2 *
      (heightBound z ^ distinct z) * (heightBound z ^ distinct z) ^ distinct z := by
    rcases lt_trichotomy (indexOf z i) (indexOf z j) with h|h|h
    · simpa only [node_index, ← neg_sub (z i) (z j), neg_sq] using vdm_up z h
    · exact (hij (by simpa using congrArg (node z) h)).elim
    · simpa only [node_index] using vdm_up z h
  have h1 : (1 : ℝ) ≤ (Fintype.card I : ℝ) + 1 := by simp
  have hm := prod_up univ (mult z) h1 (fun i => (mult_bd z i).1.le)
    (fun i => (mult_bd z i).2.trans (by linarith))
  exact (mul_le_mul hm hv (sq_nonneg _) (hp.le.trans hm)).trans_eq (by unfold mag; ring)

end MatrixComplexity.BatchedTop1
