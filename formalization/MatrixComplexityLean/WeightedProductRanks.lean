import MatrixComplexityLean.CircuitMatrixProducts
import MatrixComplexityLean.EqualOuterRankScaling

/-!
# Exact ranks of products with three independent weights

The exponent is the infimum of ordinary power bounds on the minimum
number of real rank-one summands. All statements include zero weights.
-/

noncomputable section

namespace MatrixComplexity.CircuitWork

open DeltaRule DeltaRule.RectangularRankPowerProgram AsymptoticCosts Filter

variable {m p n u v w r : ℕ} {a b c τ : ℝ}

def rectRank (m p n : ℕ) := sInf {r | Nonempty (RectangularDecomposition m p n r)}

theorem rectRank_spec (m p n : ℕ) : Nonempty (RectangularDecomposition m p n (rectRank m p n)) :=
  csInf_mem (s := {r | Nonempty (RectangularDecomposition m p n r)})
    ⟨_,⟨entrywiseRectangularCoefficients m p n⟩⟩

theorem rectRank_le (h : Nonempty (RectangularDecomposition m p n r)) : rectRank m p n ≤ r :=
  csInf_le (s := {r | Nonempty (RectangularDecomposition m p n r)}) (OrderBot.bddBelow _) h

theorem rectRank_rotate (m p n : ℕ) : rectRank m p n = rectRank p n m := by
  unfold rectRank
  congr 1
  ext r
  exact rectangularCoefficients_nonempty_rotate_iff _ _ _ _

theorem rectRank_symm (m p n : ℕ) : rectRank m p n = rectRank n p m := by
  have h (a b c : ℕ) : rectRank c b a ≤ rectRank a b c := by
    obtain ⟨D⟩ := rectRank_spec a b c
    refine rectRank_le ⟨⟨fun t i => D.right t i.swap, fun t i => D.left t i.swap,
      fun t i => D.output t i.swap, ?_⟩⟩
    intro i j k
    have htest : (i.1 = k.1 ∧ i.2 = j.1 ∧ j.2 = k.2) ↔
        (j.2 = k.2 ∧ j.1 = i.2 ∧ i.1 = k.1) := by grind
    have he : rectangularCoefficients i j k = rectangularCoefficients j.swap i.swap k.swap := by
      simp only [rectangularCoefficients,Prod.fst_swap,Prod.snd_swap,htest]
    rw [he,D.computes]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact le_antisymm (h _ _ _) (h _ _ _)

theorem rectRank_mono (hm : m ≤ u) (hp : p ≤ v) (hn : n ≤ w) :
    rectRank m p n ≤ rectRank u v w := by
  obtain ⟨D⟩ := rectRank_spec u v w
  refine rectRank_le ⟨⟨fun t i => D.left t (Fin.castLE hm i.1,Fin.castLE hp i.2),
    fun t i => D.right t (Fin.castLE hp i.1,Fin.castLE hn i.2),
    fun t i => D.output t (Fin.castLE hm i.1,Fin.castLE hn i.2),?_⟩⟩
  intro i j k
  simpa only [rectangularCoefficients,Fin.castLE_inj] using
    D.computes (Fin.castLE hm i.1,Fin.castLE hp i.2)
      (Fin.castLE hp j.1,Fin.castLE hn j.2) (Fin.castLE hm k.1,Fin.castLE hn k.2)

theorem rectRank_pairs (hm : 0 < m) (hp : 0 < p) (hn : 0 < n)
    (D : RectangularDecomposition m p n r) : m*p ≤ r ∧ p*n ≤ r ∧ m*n ≤ r := by
  refine ⟨cardinal_leftInputs_le_rank hn D,
    cardinal_leftInputs_le_rank hm (rotateRectangularCoefficients D),?_⟩
  rw [Nat.mul_comm]
  exact cardinal_leftInputs_le_rank hp (rotateRectangularCoefficients (rotateRectangularCoefficients D))

def side (a : ℝ) (n : ℕ) := ⌈(n:ℝ)^a⌉₊
def weightedRank (a b c : ℝ) (n : ℕ) := (rectRank (side a n) (side b n) (side c n) : ℝ)

@[simp] theorem side_unit (n : ℕ) : side 1 n = n := by simp [side]
@[simp] theorem side_zero (n : ℕ) : side 0 n = 1 := by simp [side]
theorem side_pos (a : ℝ) (hn : 0 < n) : 0 < side a n := Nat.ceil_pos.mpr (by positivity)
theorem side_ge (a : ℝ) (n : ℕ) : (n:ℝ)^a ≤ side a n := Nat.le_ceil _
theorem side_growth (ha : 0 ≤ a) : PowerGrowth (fun n => (side a n:ℝ)) a := PowerGrowth.ceil_pow ha

theorem weighted_iff : WeightedRankBigO a b c τ ↔
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, weightedRank a b c n ≤ C*(n:ℝ)^τ := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    filter_upwards [h] with n hn
    obtain ⟨r,D,hr⟩ := hn
    exact (Nat.cast_le.mpr (rectRank_le D)).trans hr
  · rintro ⟨C,hC,h⟩
    exact ⟨C,hC,h.mono fun _ hv => ⟨_,rectRank_spec _ _ _,hv⟩⟩

theorem rankOmega_rotate (a b c : ℝ) : rankOmega a b c = rankOmega b c a := by
  unfold rankOmega
  congr 1
  ext τ
  change WeightedRankBigO _ _ _ _ ↔ WeightedRankBigO _ _ _ _
  rw [weighted_iff,weighted_iff,show weightedRank a b c = weightedRank b c a from
    funext fun _ => congrArg Nat.cast (rectRank_rotate _ _ _)]

theorem rankOmega_symm (a b c : ℝ) : rankOmega a b c = rankOmega c b a := by
  unfold rankOmega
  congr 1
  ext τ
  change WeightedRankBigO _ _ _ _ ↔ WeightedRankBigO _ _ _ _
  rw [weighted_iff,weighted_iff,show weightedRank a b c = weightedRank c b a from
    funext fun _ => congrArg Nat.cast (rectRank_symm _ _ _)]

theorem weighted_entrywise (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Admissible (weightedRank a b c) (a+c+b) := by
  apply (((side_growth ha).mul (side_growth hc)).mul (side_growth hb)).upper.reduce
  exact Eventually.of_forall fun n => by
    have h := rectRank_le ⟨entrywiseRectangularCoefficients (side a n) (side b n) (side c n)⟩
    simpa [weightedRank] using (Nat.cast_le (α:=ℝ)).mpr h

theorem weighted_nonempty (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    {τ | WeightedRankBigO a b c τ}.Nonempty :=
  ⟨_,weighted_iff.mpr (weighted_entrywise ha hb hc 1 zero_lt_one)⟩

theorem weighted_lower (h : WeightedRankBigO a b c τ) : a+b ≤ τ := by
  obtain ⟨C,hC,h⟩ := weighted_iff.mp h
  have hu : Admissible (weightedRank a b c) τ := by
    intro ε hε
    refine ⟨C,hC,?_⟩
    filter_upwards [h,eventually_ge_atTop 1] with n hv hn
    exact hv.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hn) (le_add_of_nonneg_right hε.le)) hC.le)
  apply le_of_lowerBound_of_admissible _ hu
  apply lowerBound_of_scaled_bound (C:=1) zero_lt_one
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨D⟩ := rectRank_spec (side a n) (side b n) (side c n)
  have h1 := cardinal_leftInputs_le_rank (side_pos c hn) D
  rw [one_mul,Real.rpow_add (by positivity)]
  exact (mul_le_mul (side_ge a n) (side_ge b n) (by positivity) (by positivity)).trans
    (by simpa [weightedRank] using (Nat.cast_le (α:=ℝ)).mpr h1)

theorem omega_pairs (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a+b ≤ rankOmega a b c ∧ b+c ≤ rankOmega a b c ∧ a+c ≤ rankOmega a b c := by
  refine ⟨le_csInf (weighted_nonempty ha hb hc) fun _ h => weighted_lower h,?_,?_⟩
  · rw [rankOmega_rotate]
    exact le_csInf (weighted_nonempty hb hc ha) fun _ h => weighted_lower h
  · rw [rankOmega_rotate,rankOmega_rotate b,add_comm]
    exact le_csInf (weighted_nonempty hc ha hb) fun _ h => weighted_lower h

theorem omega_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ rankOmega a b c := (add_nonneg ha hb).trans (omega_pairs ha hb hc).1

theorem weighted_upper (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Admissible (weightedRank a b c) (rankOmega a b c) := by
  intro ε hε
  obtain ⟨τ,hτ,h⟩ := exists_lt_of_csInf_lt (weighted_nonempty ha hb hc)
    (show rankOmega a b c < rankOmega a b c + ε from lt_add_of_pos_right _ hε)
  obtain ⟨C,hC,hg⟩ := weighted_iff.mp hτ
  refine ⟨C,hC,?_⟩
  filter_upwards [hg,eventually_ge_atTop 1] with n hv hn
  exact hv.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) h.le) hC.le)

theorem omega_le_of_upper (h : Admissible (weightedRank a b c) τ) : rankOmega a b c ≤ τ :=
  le_of_forall_pos_le_add fun ε he => csInf_le (s := {t | WeightedRankBigO a b c t})
    ⟨a+b,fun _ h' => weighted_lower h'⟩ (weighted_iff.mpr (h ε he))

end MatrixComplexity.CircuitWork
