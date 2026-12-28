import MatrixComplexityLean.TopBudgets

/-! # Rectangular exponent with unequal query and label counts -/

noncomputable section
namespace MatrixComplexity.BatchedTop1

open Set Filter MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork
open scoped Topology

variable {I J L X A Y : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype A] [Fintype X]


open AsymptoticCosts DeltaRule

variable {a b e : ℝ} {n r c d K : ℕ} {rat : Bool}

def topWork (rat : Bool) (r c d : ℕ) : ℝ :=
  if h : c = 0 then 0 else
    letI : NeZero c := ⟨h⟩
    (workMin rat univ (predict (r := r) (c := c) (d := d)):ℝ)

theorem top_eq (rat : Bool) (r c d : ℕ) [NeZero c] :
    topWork rat r c d = (workMin rat univ (predict (r := r) (c := c) (d := d)):ℝ) := by
  simp [topWork,NeZero.ne c]

theorem scan_work (rat : Bool) (r c d : ℕ) :
    topWork rat r c d ≤ (rectWork r d c:ℝ)+(r:ℝ)*c := by
  by_cases h : c = 0
  · simp [topWork,h]
  letI : NeZero c := ⟨h⟩
  rw [top_eq]
  exact_mod_cast (scan_upper rat r c d univ).fits.work_le.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left r (Nat.sub_le c 1)) _)

theorem top_upper (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (rat : Bool) :
    Admissible (fun n => topWork rat (side a n) (side b n) (side e n))
      (rankOmega a e b) :=
  ((weighted_work_upper ha he hb).add (((side_growth ha).mul (side_growth hb)).upper.weaken
    (omega_pairs ha he hb).2.2)).reduce (Eventually.of_forall fun _ => scan_work ..)

theorem small_side (ha : 0 < a) (hK : 0 < K) (h : 4 ≤ (K:ℝ)^a)
    (hn : 2*K ≤ n) : 2*side a (n/K) ≤ side a n := by
  have hm : 2 ≤ n/K := (Nat.le_div_iff_mul_le hK).mpr hn
  have hm' : 1 ≤ ((n/K:ℕ):ℝ)^a := Real.one_le_rpow (by norm_cast; omega) ha.le
  have h1 : ((n/K:ℕ):ℝ)*K ≤ n := by exact_mod_cast Nat.div_mul_le_self n K
  have h2 := Real.rpow_le_rpow (by positivity) h1 ha.le
  rw [Real.mul_rpow (by positivity) (by positivity)] at h2
  have h3 : (side a (n/K):ℝ) < ((n/K:ℕ):ℝ)^a + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h4 := side_ge a n
  have h5 : 2*(side a (n/K):ℝ) ≤ (side a n:ℝ) := by nlinarith
  exact_mod_cast h5

theorem scaled_side (ha : 0 < a) : ∀ᶠ n : ℕ in atTop, 4 ≤ (n:ℝ)^a :=
  (PowerGrowth.nat.rpow a).tendsto (by positivity) |>.eventually (eventually_ge_atTop 4)

theorem top_unequal (wilkie : Wilkie)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < e) (hmin : min a b ≤ e) (rat : Bool) :
    SharpGrowth (fun n => topWork rat (side a n) (side b n) (side e n))
      (rankOmega a e b) := by
  obtain ⟨K,hK,hu,hv,hw⟩ := ((eventually_ge_atTop 1).and ((scaled_side ha).and
    ((scaled_side hb).and (scaled_side he)))).exists
  let w := rankOmega a e b
  have hw0 : 0 ≤ w := omega_nonneg ha.le he.le hb.le
  refine ⟨top_upper ha.le hb.le he.le rat, (2*(K:ℝ))^w*12,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*K)] with n hn
  have hm : 2 ≤ n/K := (Nat.le_div_iff_mul_le hK).mpr hn
  have h1 := small_side ha hK hu hn
  have h2 := small_side hb hK hv hn
  have h3 := small_side he hK hw hn
  have h4 := side_pos b (show 0 < n/K by omega)
  have h5 : min (side a (n/K)) (side b (n/K)) ≤ side e (n/K) := by
    rcases le_total a b with hh|hh
    · rw [min_eq_left hh] at hmin
      exact (min_le_left ..).trans (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le
        (by norm_cast; omega) hmin))
    · rw [min_eq_right hh] at hmin
      exact (min_le_right ..).trans (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le
        (by norm_cast; omega) hmin))
  letI : NeZero (side b n) := ⟨by omega⟩
  obtain ⟨l,hl⟩ := work_attained (scan_upper rat (side a n) (side b n) (side e n) univ).fits
  have hlow := unequal_cost wilkie ha.le he.le hb.le hl hm
    (show side a (n/K) ≤ _ by omega) (show 1+side b (n/K) ≤ _ by omega)
    (show side e (n/K) + min (side a (n/K)) (side b (n/K)) ≤ _ by omega)
  have hn' : n ≤ 2*K*(n/K) := by
    have hh := (Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_self (n/K))
    nlinarith [Nat.mul_le_mul_left K hm]
  have hh : (n:ℝ) ≤ 2*(K:ℝ)*((n/K:ℕ):ℝ) := by exact_mod_cast hn'
  apply (Real.rpow_le_rpow (by positivity) hh hw0).trans
  rw [Real.mul_rpow (by positivity) (by positivity),top_eq,mul_assoc _ 12]
  exact mul_le_mul_of_nonneg_left hlow (by positivity)

end MatrixComplexity.BatchedTop1
