import MatrixComplexityLean.CoefficientAsymptoticSum
import MatrixComplexityLean.RectangularRankBase
import MatrixComplexityLean.GrowthCalculus

/-!
# Equal outer weights and the literal rank exponent

The ceiling convention and the infimum of ordinary big-O exponents
are retained on all three axes. Floors enter only the lower bound.
-/

noncomputable section

namespace MatrixComplexity.DeltaRule

open BilinearAlgorithms Filter AsymptoticCosts

variable {a b τ : ℝ}

def WeightedRankBigO (a b c τ : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop,
    ∃ r : ℕ, Nonempty (CoefficientDecomposition (rectangularCoefficients
      (I := Fin ⌈(N:ℝ)^a⌉₊) (J := Fin ⌈(N:ℝ)^b⌉₊) (K := Fin ⌈(N:ℝ)^c⌉₊)) (Fin r)) ∧
      (r:ℝ) ≤ C*(N:ℝ)^τ

def rankOmega (a b c : ℝ) := sInf {τ | WeightedRankBigO a b c τ}

theorem equalOuter_rank_bound {m n r : ℕ} (hm : 1 < m) (ha : 0 ≤ a) (hn : (m:ℝ)^a ≤ n)
    (D : CoefficientDecomposition (rectangularCoefficients
        (I := Fin m) (J := Fin n) (K := Fin m)) (Fin r)) :
    (m:ℝ)^rectangularRankExponent a ≤ r := by
  have h : CoefficientRankAtMost (batchProductCoefficients 1 m n m) r := by
    refine ⟨Fin r, Finset.univ, (fun t x => D.left t x.2), (fun t y => D.right t y.2),
      (fun t z => D.output t z.2), by simp, ?_⟩
    intro e
    simpa only [batchProductCoefficients, independentCopies, Subsingleton.elim e.1.1 e.2.1.1,
      Subsingleton.elim e.2.1.1 e.2.2.1, and_self, if_true] using D.computes e.1.2 e.2.1.2 e.2.2.2
  simpa using equalRectangular_exactRank_sum (by decide) hm ha hn h

theorem weightedRank_upper (ha : 0 < a) (hb : 0 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    WeightedRankBigO a b a (a*rectangularRankExponent (b/a)+ε) := by
  have hm := PowerGrowth.ceil_pow ha.le
  have ht : Tendsto (fun n : ℕ => ⌈(n:ℝ)^a⌉₊) atTop atTop :=
    tendsto_natCast_atTop_iff.mp (hm.tendsto ha)
  let δ := ε/2/a
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hC,h⟩ := (hm.rpow (rectangularRankExponent (b/a)+δ)).upper _ (half_pos hε)
  rw [show a*(rectangularRankExponent (b/a)+δ)+ε/2 = a*rectangularRankExponent (b/a)+ε by
    unfold δ; field_simp; ring] at h
  have hba := div_nonneg hb ha.le
  refine ⟨C,hC,?_⟩
  filter_upwards [h, ht.eventually (eventually_exists_rectangularRankBase hba hd)] with n hn hR
  obtain ⟨_,r,⟨D⟩,hr⟩ := hR
  have hle : ⌈(n:ℝ)^b⌉₊ ≤ ⌈(⌈(n:ℝ)^a⌉₊:ℝ)^(b/a)⌉₊ := by
    apply Nat.ceil_mono
    have h' := Real.rpow_le_rpow (show 0 ≤ (n:ℝ)^a by positivity) (Nat.le_ceil _) hba
    rwa [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ ha.ne'] at h'
  exact ⟨r,⟨restrictRectangularShape le_rfl hle le_rfl D⟩,hr.trans hn⟩

theorem weightedRank_lower (ha : 0 < a) (hb : 0 ≤ b) (h : WeightedRankBigO a b a τ) :
    a*rectangularRankExponent (b/a) ≤ τ := by
  have hm : PowerGrowth (fun N : ℕ => (⌊(N:ℝ)^a⌋₊:ℝ)) a := by
    have ht : PowerGrowth (fun N : ℕ => (N:ℝ)^a) a := by simpa using PowerGrowth.nat.rpow a
    exact ht.floor ((ht.tendsto ha).eventually_ge_atTop _)
  apply le_of_lowerBound_of_admissible (hm.rpow (rectangularRankExponent (b/a))).lower
  obtain ⟨C,hC,hg⟩ := h
  intro ε he
  refine ⟨C,hC,?_⟩
  filter_upwards [hg,(hm.tendsto ha).eventually_ge_atTop 2,eventually_ge_atTop 1] with n hn hu h1
  obtain ⟨r,⟨D⟩,hr⟩ := hn
  have hf : ⌊(n:ℝ)^a⌋₊ ≤ ⌈(n:ℝ)^a⌉₊ := Nat.floor_le_ceil _
  have hv : 1 < ⌊(n:ℝ)^a⌋₊ := by exact_mod_cast (show (2:ℝ) ≤ (⌊(n:ℝ)^a⌋₊:ℝ) from hu)
  have hba := div_nonneg hb ha.le
  have hp : (⌊(n:ℝ)^a⌋₊:ℝ)^(b/a) ≤ ⌈(n:ℝ)^b⌉₊ := by
    apply le_trans _ (Nat.le_ceil _)
    have h' := Real.rpow_le_rpow (by positivity) (Nat.floor_le (show 0 ≤ (n:ℝ)^a by positivity)) hba
    rwa [← Real.rpow_mul (by positivity), mul_div_cancel₀ _ ha.ne'] at h'
  refine (equalOuter_rank_bound hv hba hp (restrictRectangularShape hf le_rfl hf D)).trans (hr.trans ?_)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) (le_add_of_nonneg_right he.le)) hC.le

theorem rankOmega_equalOuter (ha : 0 < a) (hb : 0 ≤ b) :
    rankOmega a b a = a * rectangularRankExponent (b/a) := by
  let S := {τ | WeightedRankBigO a b a τ}
  have h : ∀ t ∈ S, a*rectangularRankExponent (b/a) ≤ t := fun _ ht => weightedRank_lower ha hb ht
  have hs : S.Nonempty := ⟨_,weightedRank_upper ha hb zero_lt_one⟩
  apply le_antisymm _ (le_csInf hs h)
  exact le_of_forall_pos_le_add fun ε he =>
    csInf_le (show BddBelow S from ⟨_,h⟩) (weightedRank_upper ha hb he)

theorem rankOmega_unitOuter (ha : 0 ≤ a) : rankOmega 1 a 1 = rectangularRankExponent a := by
  simpa using rankOmega_equalOuter zero_lt_one ha

theorem rankOmega_longFirst (ha : 0 < a) : rankOmega 1 a a = poweredOuterRankExponent a := by
  rw [poweredOuterRankExponent_eq_longFirst ha]
  unfold rankOmega
  congr 1
  ext τ
  change WeightedRankBigO 1 a a τ ↔ LongFirstRankBigO a τ
  unfold WeightedRankBigO LongFirstRankBigO
  apply exists_congr
  intro C
  apply and_congr_right
  intro _
  apply eventually_congr
  filter_upwards with N
  rw [Real.rpow_one, Nat.ceil_natCast]

end MatrixComplexity.DeltaRule
