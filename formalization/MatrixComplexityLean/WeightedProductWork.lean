import MatrixComplexityLean.WeightedProductRanks
import MatrixComplexityLean.ClippingExponents

/-!
# A fixed rectangular base controls all products at the same weights

The power algorithm has logarithmic overhead. We apply it twice, once
to exclude anomalously small finite ranks and once at a base whose rank
approaches the infimum. This also identifies the liminf definition.
-/

noncomputable section

namespace MatrixComplexity.CircuitWork

open DeltaRule DeltaRule.RectangularRankPowerProgram AsymptoticCosts Filter
open scoped Topology

variable {m p n u v w r s d : ℕ} {a b c τ ε : ℝ}

def rectWork (m p n : ℕ) := sInf {w | Provides m p n w}

theorem rectWork_spec (m p n : ℕ) : Provides m p n (rectWork m p n) :=
  csInf_mem (s := {w | Provides m p n w}) ⟨_,naiveProvides _ _ _⟩

theorem rectWork_le (h : Provides m p n w) : rectWork m p n ≤ w :=
  csInf_le (s := {w | Provides m p n w}) (OrderBot.bddBelow _) h

theorem rectWork_mono (hm : m ≤ u) (hp : p ≤ v) (hn : n ≤ w) : rectWork m p n ≤ rectWork u v w :=
  rectWork_le ((rectWork_spec u v w).restrict hm hp hn)

theorem rectRank_of_df (h : DF (matrixMap (Fin m) (Fin p) (Fin n)) s) : rectRank m p n ≤ 2*s :=
  rectRank_le (PerExampleGradientClipping.rank_of_matrix_df h)

theorem rectRank_le_work (m p n : ℕ) : rectRank m p n ≤ 2 * rectWork m p n :=
  rectRank_of_df ((rectWork_spec _ _ _).get (by simp) (by simp) (by simp))

def weightedWork (a b c : ℝ) (n : ℕ) := (rectWork (side a n) (side b n) (side c n):ℝ)

theorem weightedRank_le_work (a b c : ℝ) (n : ℕ) :
    weightedRank a b c n ≤ 2 * weightedWork a b c n := by
  simpa [weightedRank,weightedWork] using (Nat.cast_le (α:=ℝ)).mpr
    (rectRank_le_work (side a n) (side b n) (side c n))

theorem weighted_power (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 1 < d) (D : RectangularDecomposition u v w r)
    (hu : (d:ℝ)^a ≤ u) (hv : (d:ℝ)^b ≤ v) (hw : (d:ℝ)^c ≤ w)
    (ht : 0 ≤ τ) (hr : (r:ℝ) ≤ (d:ℝ)^τ) (he : 0 < ε) :
    ∃ C > (0:ℝ), ∀ᶠ N : ℕ in atTop, weightedWork a b c N ≤ C*(N:ℝ)^(τ+ε) := by
  have hu' : 0 < u := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) hu)
  have hv' : 0 < v := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) hv)
  have hw' : 0 < w := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_lt_of_le (by positivity) hw)
  obtain ⟨h₁,h₂,h₃⟩ := rectRank_pairs hu' hv' hw' D
  let S := u*v+v*w+u*w
  obtain ⟨C,hC,h⟩ := powerCost_upper hd ((Nat.mul_pos hu' hv').trans_le h₁) ht hr he S
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with N hn
  let k := Nat.log d N + 1
  have hP := (powerProvides D h₁ h₂ h₃ k).restrict (powerShape hd ha hu N).2
    (powerShape hd hb hv N).2 (powerShape hd hc hw N).2
  have hS : S ≤ d*S + S*d + d*d := by
    have : S ≤ d*S := by simpa using Nat.mul_le_mul_right S (show 1 ≤ d by omega)
    omega
  exact (Nat.cast_le.mpr (rectWork_le hP)).trans ((Nat.cast_le.mpr
    (show powerCost u v w r k ≤ powerCost d S d r k from
      Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hS) _))).trans hn)

theorem work_of_base (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 1 < d) (D : RectangularDecomposition u v w r)
    (hu : (d:ℝ)^a ≤ u) (hv : (d:ℝ)^b ≤ v) (hw : (d:ℝ)^c ≤ w)
    (ht : 0 ≤ τ) (hr : (r:ℝ) ≤ (d:ℝ)^τ) :
    Admissible (weightedWork a b c) τ :=
  fun _ he => weighted_power ha hb hc hd D hu hv hw ht hr he

theorem omega_finite (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 1 < d) (D : RectangularDecomposition u v w r)
    (hu : (d:ℝ)^a ≤ u) (hv : (d:ℝ)^b ≤ v) (hw : (d:ℝ)^c ≤ w) :
    (d:ℝ)^rankOmega a b c ≤ r := by
  have hd' : 1 < (d:ℝ) := by exact_mod_cast hd
  have hdp := zero_lt_one.trans hd'
  have hr : (1:ℝ) ≤ r := by
    have h := cardinal_leftInputs_le_rank
      (show 0 < w from (Nat.cast_pos (α:=ℝ)).mp (lt_of_lt_of_le (by positivity) hw)) D
    have ht := mul_le_mul ((Real.one_le_rpow hd'.le ha).trans hu)
      ((Real.one_le_rpow hd'.le hb).trans hv) zero_le_one (Nat.cast_nonneg u)
    rw [one_mul] at ht
    exact ht.trans (by exact_mod_cast h)
  let t := Real.log r / Real.log d
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg hr) (Real.log_pos hd').le
  have he : (d:ℝ)^t = r := by
    rw [Real.rpow_def_of_pos hdp,mul_comm,div_mul_cancel₀ _ (Real.log_pos hd').ne',
      Real.exp_log (zero_lt_one.trans_le hr)]
  have hU := work_of_base ha hb hc hd D hu hv hw ht he.ge
  have hΩ : rankOmega a b c ≤ t :=
    omega_le_of_upper ((hU.scale (show (0:ℝ) < 2 by norm_num)).reduce
      (Eventually.of_forall (weightedRank_le_work _ _ _)))
  exact (Real.rpow_le_rpow_of_exponent_le hd'.le hΩ).trans_eq he

theorem weighted_exact_lower (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 1 < d) :
    (d:ℝ)^rankOmega a b c ≤ weightedRank a b c d :=
  omega_finite ha hb hc hd (rectRank_spec _ _ _).some (side_ge _ _) (side_ge _ _) (side_ge _ _)

theorem weighted_growth (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    PowerGrowth (weightedRank a b c) (rankOmega a b c) := by
  refine ⟨weighted_upper ha hb hc,lowerBound_of_scaled_bound zero_lt_one ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  rw [one_mul]
  exact weighted_exact_lower ha hb hc hn

theorem weighted_work_upper (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Admissible (weightedWork a b c) (rankOmega a b c) := by
  intro ε he
  obtain ⟨d,hr,hd⟩ := ((eventually_le_rpow_of_admissible (weighted_upper ha hb hc) (half_pos he)).and
    (eventually_ge_atTop (2:ℕ))).exists
  obtain ⟨D⟩ := rectRank_spec (side a d) (side b d) (side c d)
  have h := weighted_power ha hb hc hd D (side_ge _ _) (side_ge _ _) (side_ge _ _)
    (add_nonneg (omega_nonneg ha hb hc) (half_pos he).le) hr (half_pos he)
  rwa [add_assoc,add_halves] at h

theorem weighted_work_growth (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    PowerGrowth (weightedWork a b c) (rankOmega a b c) :=
  ⟨weighted_work_upper ha hb hc,(weighted_growth ha hb hc).lower.transfer (by norm_num : (0:ℝ) < 2)
    (Eventually.of_forall (weightedRank_le_work _ _ _))⟩

theorem rankOmega_liminf (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    liminf (fun n : ℕ => Real.log (weightedRank a b c n) / Real.log n) atTop = rankOmega a b c :=
  (tendsto_logRatio_of_upper_lower (weighted_upper ha hb hc)
    (weighted_growth ha hb hc).lower).liminf_eq

end MatrixComplexity.CircuitWork
