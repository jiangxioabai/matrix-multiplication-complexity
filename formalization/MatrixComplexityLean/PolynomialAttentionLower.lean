import MatrixComplexityLean.PolynomialAttentionGradient
import MatrixComplexityLean.PolynomialAttentionDimensions

/-! # The lower exponent, including the uniform local quantifier -/

noncomputable section

namespace MatrixComplexity.ExactPolynomialAttention

open AsymptoticCosts DeltaRule CircuitWork Selectors BilinearAlgorithms Filter Set

variable {a : ℝ} {r k N : ℕ}

def directBound (k : ℕ) (a : ℝ) (N : ℕ) :=
  (copies k a (blockSize k a N):ℝ) *
    (blockSize k a N:ℝ)^rectangularRankExponent (aspect k a)

theorem directBound_growth (k : ℕ) (ha : 0 < a) (ha' : a ≤ 1) :
    PowerGrowth (directBound k a) (lower k a) :=
  (copies_growth k ha ha').mul ((block_growth k ha).rpow _)

/-- Theorem 5.3 holds simultaneously for every regular open
domain and every program, including domains that vary with N. -/
def LocalLower (r : ℕ) (a e : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ N : ℕ in atTop,
    ∀ (U : Set (Data (Inputs N (width a N)))) (s : ℕ), IsOpen U → U.Nonempty →
      EAC U (attention N (width a N) r) s → (N:ℝ)^(e-ε) ≤ s

theorem degree_dependent_lower (hr : Even r) (hr' : 2 ≤ r) (ha : 0 < a) (ha' : a ≤ 1) :
    LocalLower r a (lower (r-2) a) := by
  let k := r-2
  have hK : (0:ℝ) < rankFactor r := Nat.cast_pos.mpr (by unfold rankFactor; omega)
  have h := (directBound_growth k ha ha').scale (inv_pos.mpr hK)
  intro ε he
  filter_upwards [h.lower ε he, eventually_ge_atTop 2,
    (block_growth k ha).tendsto ha |>.eventually_ge_atTop 2] with N hs hN hm
  intro U s ho hu hc
  let m := blockSize k a N
  let g := copies k a m
  let n := ⌈(m:ℝ)^aspect k a⌉₊
  have hm2 : 2 ≤ m := by exact_mod_cast (show (2:ℝ) ≤ m from hm)
  have hm1 : 1 ≤ m := by omega
  have hg : 0 < g := copies_pos k ha ha' hm1
  have hrow : g*n ≤ N := copies_fit_rows k ha ha' (by omega) hm1
  have hrow' : g*m ≤ N := (Nat.mul_le_mul_left g (block_inner k ha hm1)).trans hrow
  have hRank := direct_sum_inside hN hr hr' ho hu hc hrow' hrow (block_fits k a N)
    (copies_fit_labels k ha hm1)
  have hsum := equalRectangular_exactRank_sum hg (show 1 < m from hm2)
    (zero_le_one.trans (aspect_ge k ha)) (Nat.le_ceil _) hRank
  apply hs.trans
  apply (inv_mul_le_iff₀ hK).mpr
  rw [Nat.cast_mul] at hsum
  exact hsum

theorem LocalLower.global {e : ℝ} (h : LocalLower r a e) (hr : Even r) :
    LowerBound (cost r a) e := by
  intro ε he
  filter_upwards [h ε he,eventually_ge_atTop 1] with N hl hN
  letI : NeZero N := ⟨by omega⟩
  exact hl univ _ isOpen_univ univ_nonempty (C_attained hr _)

theorem gamma_bounds {σ : ℕ} (hσ : 0 < σ) (ha : 0 < a) (ha' : a ≤ 1) :
    lower (2*σ-2) a ≤ gamma (2*σ) a ∧ gamma (2*σ) a ≤ upper σ a := by
  have hu := (two_evaluation_orders hσ ha).1
  have hr : Even (2*σ) := even_two_mul _
  exact ⟨((degree_dependent_lower hr (by omega) ha ha').global hr).le_logExponent hu,
    hu.logExponent_le (cost_pos hr (by omega) a)⟩

theorem gamma_mono {l : ℕ} (hl : Even l) (hl' : 1 ≤ l) (hr : Even r) (hle : l ≤ r)
    (ha : 0 < a) : gamma l a ≤ gamma r a := by
  have hr' : 1 ≤ r := hl'.trans hle
  have hu := normalized_upper hr (score_order r ha.le)
  apply logExponent_of_reduction hu (cost_pos hl hl' a)
    ((cost_pos hr hr' a).mono (fun _ hx => zero_lt_one.trans_le hx))
    (show (0:ℝ) < ((2*kernelFactor r+2:ℕ):ℝ) by positivity)
  filter_upwards [eventually_ge_atTop 2] with N hn
  unfold cost
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr (degree_monotone hn hr hr' hl hle _)

theorem lower_quadratic (ha : 0 < a) (ha' : a ≤ 1) :
    lower 0 a = poweredOuterRankExponent a := by
  rw [poweredOuterRankExponent_eq ha ⟨_,rectangularRankAdmissible_entrywise (one_div_pos.mpr ha).le⟩]
  simp [lower, aspect, tau, min_eq_left (sub_nonneg.mpr ha')]

/-- Theorem 4.1. PowerGrowth is equivalent to an actual error tending
to zero in the exponent. The second conjunct gives the local lower bound. -/
theorem quadratic_exact (ha : 0 < a) (ha' : a ≤ 1) :
    PowerGrowth (cost 2 a) (poweredOuterRankExponent a) ∧
    LocalLower 2 a (poweredOuterRankExponent a) ∧ gamma 2 a = poweredOuterRankExponent a := by
  have h : LocalLower 2 a (lower 0 a) := degree_dependent_lower (by decide) le_rfl ha ha'
  rw [lower_quadratic ha ha'] at h
  have hu := normalized_upper (even_two_mul 1) (feature_order (by decide : 0 < 1) ha)
  simp only [Nat.cast_one, one_mul, mul_one] at hu
  have hpower : PowerGrowth (cost 2 a) (poweredOuterRankExponent a) := ⟨hu,h.global (by decide)⟩
  exact ⟨hpower,h,le_antisymm (hu.logExponent_le (cost_pos (by decide) (by decide) _))
    (hpower.lower.le_logExponent hu)⟩

theorem square_exact (hr : Even r) (hr' : 2 ≤ r) :
    PowerGrowth (fun N => (C N N r:ℝ)) (rectangularRankExponent 1) ∧
    gamma r 1 = rectangularRankExponent 1 := by
  have ha : (0:ℝ)<1 := zero_lt_one
  have h := (degree_dependent_lower hr hr' ha le_rfl).global hr
  have ht : tau (r-2) 1 = 0 := by simp [tau]
  simp only [lower, aspect, ht, sub_zero, div_one, one_mul, zero_add] at h
  have hu := normalized_upper hr (score_order r ha.le)
  refine ⟨?_,le_antisymm (hu.logExponent_le (cost_pos hr (by omega) _)) (h.le_logExponent hu)⟩
  have hp : PowerGrowth (cost r 1) (rectangularRankExponent 1) := ⟨hu,h⟩
  unfold cost at hp
  simpa only [cost,width,Real.rpow_one,Nat.ceil_natCast] using hp

end MatrixComplexity.ExactPolynomialAttention
