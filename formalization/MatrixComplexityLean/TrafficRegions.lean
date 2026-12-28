import MatrixComplexityLean.TrafficBalance

/-! # Transitions, boundary equalities and strict separation of the two formulae -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

open AsymptoticCosts DeltaRule
open MemoryRecomputationAttention (SortedFormula)
variable {x y z α' β γ τ : ℝ} {F G U V W A B C L M T P : ℕ → ℕ}

theorem tiled_two (ha : α ≤ 1) (hm : μ ≤ 2*α) : 2 ≤ tiled α μ := by
  have h := (omega_pairs (a:=1-μ/2) (b:=α-μ/2) (c:=1-μ/2)
    (by linarith) (by linarith) (by linarith)).2.2
  unfold tiled
  linarith

theorem threshold (ha : α ≤ 1) : tiled α (2*α) = 2 := by
  unfold tiled
  rw [show α-2*α/2=0 by ring,show 1-2*α/2=1-α by ring]
  have h := omega_le_of_upper (weighted_entrywise (sub_nonneg.mpr ha)
    (le_refl 0) (sub_nonneg.mpr ha))
  have he := (omega_pairs (sub_nonneg.mpr ha) (le_refl 0) (sub_nonneg.mpr ha)).2.2
  linarith

theorem batch_gap (H : SortedFormula) (ha : α ≤ 1) (hm : μ ≤ 2*α) :
    batches α μ + (1-α)/2 ≤ tiled α μ := by
  have he := rank_max H (x:=1-μ/2) (y:=α-μ/2) (by linarith) (by linarith)
    (τ:=1/2) ⟨by norm_num,by norm_num⟩
  unfold curved at he
  unfold batches tiled
  linarith

theorem span_compare (H : SortedFormula) (ha : 0 < α) (ha' : α ≤ 1)
    (hm : μ ≤ 2*α) (hm' : μ ≤ 1) (hm0 : 0 ≤ μ) :
    scores α μ ≤ tiled α μ ∧ (α < 1 → 0 < μ → scores α μ < tiled α μ) := by
  obtain ⟨t,ht,he,_⟩ := optimum H (sub_nonneg.mpr hm') ha.le
  have hi := rank_max H (x:=1-μ/2) (y:=α-μ/2) (by linarith) (by linarith) ht
  have hb : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hc : 0 < 2-t := by linarith
  have hd : scores α μ + μ/2*(1-t)*(2-t) ≤ tiled α μ := by
    unfold tiled scores
    rw [he]
    unfold curved at hi ⊢
    linarith
  constructor
  · exact (le_add_of_nonneg_right (by positivity)).trans hd
  intro hu hp
  rcases hb.eq_or_lt with h|h
  · have hh : t = 1 := by linarith
    unfold scores
    rw [he,hh,curved]
    linarith [tiled_two ha' hm]
  · exact (lt_add_of_pos_right _ (by positivity)).trans_le hd

theorem wide_score (ha : 0 < α) (hm : 2*α < μ) (hm' : μ ≤ 1) :
    scores α μ < 2+2*α-μ := by
  have h := omega_le_of_upper (weighted_entrywise (sub_nonneg.mpr hm')
    ha.le (sub_nonneg.mpr hm'))
  unfold scores
  linarith

/-- Proposition 6.4. The two formulae separate throughout the open region. -/
theorem interior_gap (H : SortedFormula) (ha : 0 < α) (hu : α < 1)
    (hm : 0 < μ) (hm' : μ < 1+α) : lower α μ < upper α μ := by
  unfold lower upper
  by_cases h : μ ≤ 2*α
  · have hi : 1+α < tiled α μ := by linarith [tiled_two hu.le h]
    rw [if_pos h,if_pos h]
    refine max_lt hi (max_lt (by linarith [batch_gap H hu.le h]) ?_)
    split
    · exact (span_compare H ha hu.le h (by assumption) hm.le).2 hu hm
    · exact hi
  · have hi : 1+α < 2+2*α-μ := by linarith
    rw [if_neg h,if_neg h]
    refine max_lt hi (max_lt hi ?_)
    split
    · exact wide_score ha (lt_of_not_ge h) (by assumption)
    · exact hi

theorem square_line (H : SortedFormula) (hm : 0 ≤ μ) (hu : μ ≤ 2) :
    lower 1 μ = 9/4-μ/8 ∧ upper 1 μ = 9/4-μ/8 := by
  have hi : μ ≤ 2*(1:ℝ) := by linarith
  have he : tiled 1 μ = 9/4-μ/8 := by
    rcases hu.eq_or_lt with e|e
    · subst μ
      simpa using threshold (le_refl 1) |>.trans (by norm_num : (2:ℝ) = 9/4-2/8)
    have h : 0 < 1-μ/2 := by linarith
    unfold tiled
    rw [rank_face H h.le h.le,max_eq_left (by linarith)]
    field_simp;ring
  unfold upper lower
  rw [if_pos hi,if_pos hi,he]
  refine ⟨le_antisymm (max_le (by linarith) (max_le (by unfold batches;linarith) ?_)) ?_,rfl⟩
  · split
    · rw [← he]; exact (span_compare H one_pos le_rfl hi (by assumption) hm).1
    · linarith
  exact le_max_of_le_right (le_max_of_le_left (by unfold batches;linarith))

theorem constant_memory (H : SortedFormula) (ha : 0 < α) (hu : α ≤ 1) :
    lower α 0 = rankOmega 1 α 1 ∧ upper α 0 = rankOmega 1 α 1 := by
  have h : (0:ℝ) ≤ 2*α := by linarith
  have he : tiled α 0 = rankOmega 1 α 1 := by simp [tiled]
  have hi : scores α 0 = rankOmega 1 α 1 := by simp [scores]
  rw [lower,upper,if_pos h,if_pos h,if_pos zero_le_one,he,hi]
  rw [max_eq_right (by linarith [batch_gap H hu h] : batches α 0 ≤ rankOmega 1 α 1),
    max_eq_right (by linarith [tiled_two hu h] : 1+α ≤ rankOmega 1 α 1)]
  exact ⟨rfl,rfl⟩

theorem maximal_memory (ha : 0 < α) (hu : α ≤ 1) :
    lower α (1+α) = 1+α ∧ upper α (1+α) = 1+α := by
  unfold lower upper
  rw [if_neg (by linarith : ¬ 1+α ≤ 1)]
  rcases hu.eq_or_lt with h|h
  · subst α
    norm_num [batches]
    <;> simpa using threshold (le_refl 1)
  rw [if_neg (by linarith : ¬ 1+α ≤ 2*α),if_neg (by linarith : ¬ 1+α ≤ 2*α)]
  simp; ring

end MatrixComplexity.Communication
