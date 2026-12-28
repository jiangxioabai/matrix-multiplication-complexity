import MatrixComplexityLean.RidgeSharp
import MatrixComplexityLean.RidgeTaylorWork

/-! # A Single Ridge Regression Prediction Is as Hard as Matrix Multiplication -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open AsymptoticCosts DeltaRule Filter
open scoped Topology

variable {n d s : ℕ} {a : ℝ}

private theorem loosen (x : ℝ) (c : ℕ) (h : x ≤ constant * c) :
    x ≤ 18 * (tiles:ℝ) * c ∧ x ≤ 24 * (tiles:ℝ) * ((c:ℝ)+1) := by
  norm_num [constant,tiles] at h ⊢
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) c]

/-- Theorem 6.2. J is the absolute number of slots in the padded tiling.
The last two inequalities fix the vectors of (4) and the first coordinate. -/
theorem theorem_6_2 (ps : IteratedPuiseux)
    (ha : 0 < a) (hu : a ≤ 1) :
    ∃ J : ℕ, (∀ N, 16 ≤ side a N →
      (N:ℝ)^rankOmega a 1 a ≤ 18 * (J:ℝ) * predictionCost false N (side a N) ∧
      (N:ℝ)^rankOmega a 1 a ≤ 24 * (J:ℝ) * ((predictionCost true N (side a N):ℝ)+1) ∧
      predictionCost true N (side a N) ≤ predictionCost false N (side a N) ∧
      (N:ℝ)^rankOmega a 1 a ≤ 18 * (J:ℝ) * rectFixedCost false N (side a N) ∧
      (N:ℝ)^rankOmega a 1 a ≤ 24 * (J:ℝ) * ((rectFixedCost true N (side a N):ℝ)+1)) ∧
      (∀ N : ℕ, 16 ≤ N → (N:ℝ)^ω ≤ 18 * (J:ℝ) * coordinateCost false N ∧
        (N:ℝ)^ω ≤ 24 * (J:ℝ) * ((coordinateCost true N:ℝ)+1)) ∧
      Admissible (fun N => (predictionCost false N (side a N):ℝ)) (rankOmega a 1 a) := by
  refine ⟨tiles,?_,?_,predict_upper false ha hu⟩
  · intro N h
    have hf := finite_rect ps ha hu h false
    have ht := finite_rect ps ha hu h true
    rw [rectFixedCost,rectFixedCost,dif_pos ⟨(small_side hu h).1,h⟩,dif_pos ⟨(small_side hu h).1,h⟩]
    exact ⟨(loosen _ _ hf.2.2).1,(loosen _ _ ht.2.2).2,inclusion _ _,
      (loosen _ _ hf.1).1,(loosen _ _ ht.1).2⟩
  · intro N h
    let i : Fin N := ⟨0,by omega⟩
    rw [coordinateCost,coordinateCost,dif_pos (by omega : 0 < N),dif_pos (by omega : 0 < N)]
    exact ⟨(loosen _ _ (finite_square ps (by omega) i false).1).1,
      (loosen _ _ (finite_square ps (by omega) i true).1).2⟩

/-- Corollary 6.3, conditional on the numerical values in the paper. -/
theorem corollary_6_3 (ps : IteratedPuiseux)
    (ha : 0 < a) (hu : a ≤ 1) (hs : ω = 9/4) (hr : rankOmega 1 a a = 1+a+a^2/4)
    (ext : Bool) :
    PowerGrowth (fun N => (predictionCost ext N (side a N):ℝ)) (1+a+a^2/4) ∧
    PowerGrowth (fun N => (rectFixedCost ext N (side a N):ℝ)) (1+a+a^2/4) ∧
    PowerGrowth (fun N => (predictionCost ext N N:ℝ)) (9/4) ∧
    PowerGrowth (fun N => (coordinateCost ext N:ℝ)) (9/4) ∧
    (a < 1 → a * ω < rankOmega a 1 a ∧ 1+a < rankOmega a 1 a) := by
  have h := rect_sharp ps ext ha hu
  have e := (rankOmega_rotate a 1 a).trans hr
  rw [e] at h
  refine ⟨h.1.power,h.2.1.power,?_,hs ▸ (square_sharp ps ext).1.power,?_⟩
  · rw [← hs]
    simpa using (rect_sharp ps ext zero_lt_one le_rfl).1.power
  · intro hl
    rw [e,hs]
    constructor <;> nlinarith [mul_pos (sub_pos.mpr hl) (show 0 < 4 - a by linarith),sq_pos_of_pos ha]

/-- Corollary 6.5. SharpGrowth gives both the exponent and the lower
inequality with an absolute multiplicative constant. -/
theorem corollary_6_5 (ps : IteratedPuiseux) (ext : Bool) :
    SharpGrowth (fun n => (predictionCost ext n n:ℝ)) ω ∧
    SharpGrowth (fun n => (coordinateCost ext n:ℝ)) ω ∧
    SharpGrowth (fun n => (weightCost ext n n:ℝ)) ω ∧
    SharpGrowth (fun n => (solveCost ext n:ℝ)) ω ∧
    SharpGrowth (fun n => (oneSolveCost ext n:ℝ)) ω ∧
    SharpGrowth (fun n => (inverseCost ext n:ℝ)) ω ∧
    SharpGrowth (fun n => (multiplyCost ext n:ℝ)) ω := by
  obtain ⟨h,_,hw⟩ := rect_sharp ps ext zero_lt_one le_rfl
  simp only [side_unit] at h hw
  obtain ⟨hc,ho,hs,hi⟩ := square_sharp ps ext
  exact ⟨h,hc,hw,hs,ho,hi,mult_sharp ext⟩

/-- Lemma 6.1 includes the unit side, where a single coordinate separates rank zero. -/
theorem lemma_6_1 {r : ℕ} (ha : 0 < a) (h : Border (target (side a n) n) r) :
    (n:ℝ)^rankOmega a 1 a ≤ r := by
  by_cases hn : 1 < n
  · exact border_exponent hn ha.le h
  rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
  · have hpos : 0 < rankOmega a 1 a := by linarith [(omega_pairs ha.le zero_le_one ha.le).1]
    simp [Real.zero_rpow hpos.ne']
  · have hs : side a 1 = 1 := by simp [side]
    rw [hs] at h
    rw [Nat.cast_one,Real.one_rpow]
    suffices 1 ≤ r by exact_mod_cast this
    by_contra! hr
    let e : IJ 1 1 × IJ 1 1 × IJ 1 1 := ((0,0),(0,0),(0,0))
    have ht := h (MvPolynomial.X e) (by
      rintro u ⟨ι,v,A,B,C,hv,hu⟩
      rw [MvPolynomial.eval_X,hu e,Finset.card_eq_zero.mp (by omega : v.card = 0),Finset.sum_empty])
    simp [target,e] at ht

end MatrixComplexity.RidgePrediction
