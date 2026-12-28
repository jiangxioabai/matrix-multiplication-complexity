import MatrixComplexityLean.RidgeComparisons
import MatrixComplexityLean.EqualOuterCircuitGrowth

/-! # Admissible upper bounds and finite absolute constants -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open AsymptoticCosts DeltaRule Filter
open scoped Topology

variable {n d s : ℕ} {a : ℝ}

theorem inclusion (n d : ℕ) : predictionCost true n d ≤ predictionCost false n d :=
  (Gates.ordinary true (show AC univ (prediction (n:=n) (d:=d)) (predictionCost false n d)
    from Gates.optimal false (prediction_work n d))).le

theorem pred_upper (ha : 0 < a) (hu : a ≤ 1) :
    Admissible (fun n => (predBound n (side a n):ℝ)) (rankOmega a 1 a) := by
  have h₁ := weighted_work_upper ha.le zero_le_one ha.le
  have h₂ := (inversion_upper.reindex (side_growth ha.le) ha).weaken (scaled_square ha hu)
  have h₃ := ((PowerGrowth.nat.mul (side_growth ha.le)).upper.weaken
    (omega_pairs ha.le zero_le_one ha.le).2.1).scale (by norm_num : (0:ℝ) < 8)
  apply ((h₁.add h₂).add h₃).reduce
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [weightedWork,side_unit]
  have hd := side_small hu hn
  have h : predBound n (side a n) ≤ rectWork (side a n) n (side a n) +
      inversionCost (side a n) + 8*(n*side a n) := by
    unfold predBound weightBound
    have hq := Nat.mul_le_mul_right (side a n) hn
    have he := Nat.mul_le_mul_left (side a n) hd
    have hh := Nat.sub_le (2*side a n) 1
    nlinarith
  exact_mod_cast h

theorem predict_upper (ext : Bool) (ha : 0 < a) (hu : a ≤ 1) :
    Admissible (fun n => (predictionCost ext n (side a n):ℝ)) (rankOmega a 1 a) :=
  (pred_upper ha hu).reduce (Eventually.of_forall fun n => Nat.cast_le.mpr
    (Gates.ordinary ext (prediction_work _ _)).le)

theorem weight_upper (ext : Bool) (ha : 0 < a) (hu : a ≤ 1) :
    Admissible (fun n => (weightCost ext n (side a n):ℝ)) (rankOmega a 1 a) :=
  (pred_upper ha hu).reduce (Eventually.of_forall fun n => Nat.cast_le.mpr
    ((Gates.ordinary ext (weights_work _ _)).le.trans (Nat.le_add_right _ _)))

theorem square_upper : Admissible (fun n => (squareWork n:ℝ)) ω := by
  have h := weighted_work_upper zero_le_one zero_le_one zero_le_one
  rwa [show weightedWork 1 1 1 = fun n => (squareWork n:ℝ) by funext n; simp [weightedWork,squareWork]] at h

theorem inv_upper : Admissible (fun n => (invBound n:ℝ)) ω := by
  simpa only [invBound,Nat.cast_add] using (square_upper.add inversion_upper).add square_upper

theorem sol_upper : Admissible (fun n => (solBound n:ℝ)) ω := by
  have h := (PowerGrowth.nat.mul PowerGrowth.nat).upper.weaken
    (by linarith [omega_min] : 1+1 ≤ ω)
  apply (inv_upper.add (h.scale (by norm_num : (0:ℝ) < 2))).reduce
  refine Eventually.of_forall fun n => ?_
  exact_mod_cast (show solBound n ≤ invBound n + 2*(n*n) by
    unfold solBound; rw [← pow_two]; omega)

def constant : ℝ := (tiles : ℝ) * 12

theorem constant_pos : 0 < constant := by norm_num [constant,tiles]

theorem small_side (hu : a ≤ 1) (hd : 16 ≤ side a n) : side a n ≤ n ∧ 1 < n := by
  have h : 1 ≤ n := by
    by_contra! h
    have hz : n = 0 := by omega
    subst n
    by_cases e : a = 0
    · simp [side,e] at hd
    · simp [side,Real.zero_rpow e] at hd
  have hs := side_small hu h
  exact ⟨hs,by omega⟩

theorem finite_rect (ps : IteratedPuiseux)
    (ha : 0 < a) (hu : a ≤ 1) (hd : 16 ≤ side a n)
    (ext : Bool) :
    let h := (small_side hu hd).1
    let i := fixedRow h hd
    let j := fixedCol h hd
    (n:ℝ)^rankOmega a 1 a ≤ constant * fixedCost ext i j ∧
      fixedCost ext i j ≤ predictionCost ext n (side a n) ∧
      (n:ℝ)^rankOmega a 1 a ≤ constant * predictionCost ext n (side a n) := by
  obtain ⟨h,hn⟩ := small_side hu hd
  have hle := (fixed_of_prediction (fixedRow h hd) (fixedCol h hd)
    (Gates.optimal ext (prediction_work n (side a n)))).le
  have he := rectangular_reduction ps h hd
    (Gates.optimal ext (fixed_work _ _)).extended
  have hr := rectangular_lower hn ha.le h hd he
  rw [Nat.cast_mul,← mul_assoc,Nat.cast_ofNat] at hr
  exact ⟨hr,hle,hr.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) constant_pos.le)⟩

theorem finite_square (ps : IteratedPuiseux)
    (hn : 3 ≤ n) (i : Fin n) (ext : Bool) :
    (n:ℝ)^ω ≤ constant * fixedCost ext i i ∧ (n:ℝ)^ω ≤ constant * firstCost ext i := by
  have h₁ := square_lower hn (square_prediction ps i (Gates.optimal ext (fixed_work i i)).extended)
  have h₂ := square_lower hn (square_inverse ps i (Gates.optimal ext (first_work i)).extended)
  simp only [Nat.cast_mul,← mul_assoc,Nat.cast_ofNat] at h₁ h₂
  exact ⟨h₁,h₂⟩

end MatrixComplexity.RidgePrediction
