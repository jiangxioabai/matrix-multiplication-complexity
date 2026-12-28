import MatrixComplexityLean.RidgeRates

/-! # Sharp bounds for the square tasks and for fixed responses -/

noncomputable section
namespace MatrixComplexity.RidgePrediction

open Set MatrixProductVerification MatrixProductVerification.AnalyticRank
  BilinearAlgorithms CircuitWork Functional
open scoped BigOperators Matrix

variable {I J L K X : Type} [Field K] [CharZero K]

open AsymptoticCosts DeltaRule Filter
open scoped Topology

variable {n d s : ℕ} {a : ℝ}

theorem rank_of_matrix_eac {m p n s : ℕ}
    (h : EAC univ (matrixMap (Fin m) (Fin p) (Fin n)) s) : Nonempty (RectDecomp m p n (2*s)) := by
  let X := ProductIn (Fin m) (Fin p) (Fin n)
  let A (z : Data X) : Matrix (Fin m) (Fin p) ℝ := fun i j => z (.inl (i,j))
  let B (z : Data X) : Matrix (Fin p) (Fin n) ℝ := fun i j => z (.inr (i,j))
  let l (p : Fin m × Fin p) : Data X :=
    Sum.elim (fun q => Matrix.single p.1 p.2 (1:ℝ) q.1 q.2) (fun _ => 0)
  let r (p : Fin p × Fin n) : Data X :=
    Sum.elim (fun q => 0) (fun q => Matrix.single p.1 p.2 (1:ℝ) q.1 q.2)
  apply local_matrix_decomposition isOpen_univ univ_nonempty A B l r _ _ h
  all_goals
    intro z i j u v
    ext
    simp only [A,B,l,r,slice,Sum.elim_inl,Sum.elim_inr,Matrix.add_apply,Matrix.smul_apply,
      mul_zero,add_zero,smul_eq_mul] <;> rfl

theorem mult_sharp (ext : Bool) :
    SharpGrowth (fun n => (multiplyCost ext n : ℝ)) ω := by
  refine ⟨square_upper.reduce (Eventually.of_forall fun n =>
    Nat.cast_le.mpr (Gates.ordinary ext (square_work n)).le),2,by norm_num,?_⟩
  filter_upwards [eventually_gt_atTop 1] with n hn
  have h := weighted_exact_lower zero_le_one zero_le_one zero_le_one hn
  simp only [weightedRank,side_unit] at h
  apply h.trans
  exact_mod_cast rectRank_le (rank_of_matrix_eac (Gates.optimal ext (square_work n)).extended)

theorem fixed_of_weights (i : Fin n) (j : Fin d) (ext : Bool) :
    fixedCost ext i j ≤ weightCost ext n d := by
  let a := fun x : Data (IJ n d) => Sum.elim x (Pi.single i (1:ℝ) : Fin n → ℝ)
  have ha : DF a 0 := hardwire _ (by
    rintro (u|u)
    · exact Or.inr ⟨u,fun _ => rfl⟩
    · exact Or.inl ⟨_,fun _ => rfl⟩)
  have hg := Gates.optimal ext (weights_work n d)
  apply Gates.le
  apply ((hg.after ha (U:=univ) (fun _ _ => trivial)).view (fun _ : Unit => j)).congr
  intro x _
  change ((gram (matrixOf x))⁻¹ *ᵥ ((matrixOf x)ᵀ *ᵥ Pi.single i 1)) j = _
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_single_one]
  rfl

def rectFixedCost (ext : Bool) (n d : ℕ) :=
  if h : d ≤ n ∧ 16 ≤ d then fixedCost ext (fixedRow h.1 h.2) (fixedCol h.1 h.2) else 0

def coordinateCost (ext : Bool) (n : ℕ) :=
  if h : 0 < n then fixedCost ext (⟨0,h⟩ : Fin n) (⟨0,h⟩ : Fin n) else 0

def oneSolveCost (ext : Bool) (n : ℕ) :=
  if h : 0 < n then firstCost ext (⟨0,h⟩ : Fin n) else 0

theorem enough (ha : 0 < a) : ∀ᶠ n in atTop, 16 ≤ side a n := by
  filter_upwards [((side_growth ha.le).tendsto ha).eventually_ge_atTop 16] with n hd
  exact_mod_cast hd

theorem rect_sharp (ps : IteratedPuiseux)
    (ext : Bool) (ha : 0 < a) (hu : a ≤ 1) :
    SharpGrowth (fun n => (predictionCost ext n (side a n) : ℝ)) (rankOmega a 1 a) ∧
    SharpGrowth (fun n => (rectFixedCost ext n (side a n) : ℝ)) (rankOmega a 1 a) ∧
    SharpGrowth (fun n => (weightCost ext n (side a n) : ℝ)) (rankOmega a 1 a) := by
  refine ⟨⟨predict_upper ext ha hu,constant,constant_pos,?_⟩,
    ⟨(predict_upper ext ha hu).reduce ?_,constant,constant_pos,?_⟩,
    ⟨weight_upper ext ha hu,constant,constant_pos,?_⟩⟩
  · filter_upwards [enough ha] with n hd
    exact (finite_rect ps ha hu hd ext).2.2
  · filter_upwards [enough ha] with n hd
    rw [rectFixedCost,dif_pos ⟨(small_side hu hd).1,hd⟩]
    exact Nat.cast_le.mpr (finite_rect ps ha hu hd ext).2.1
  · filter_upwards [enough ha] with n hd
    rw [rectFixedCost,dif_pos ⟨(small_side hu hd).1,hd⟩]
    exact (finite_rect ps ha hu hd ext).1
  · filter_upwards [enough ha] with n hd
    exact (finite_rect ps ha hu hd ext).1.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (fixed_of_weights _ _ ext)) constant_pos.le)

theorem square_sharp (ps : IteratedPuiseux) (ext : Bool) :
    SharpGrowth (fun n => (coordinateCost ext n : ℝ)) ω ∧
    SharpGrowth (fun n => (oneSolveCost ext n : ℝ)) ω ∧
    SharpGrowth (fun n => (solveCost ext n : ℝ)) ω ∧
    SharpGrowth (fun n => (inverseCost ext n : ℝ)) ω := by
  have hu : Admissible (fun n => (predBound n n : ℝ)) ω := by
    simpa using pred_upper zero_lt_one le_rfl
  refine ⟨⟨hu.reduce ?_,constant,constant_pos,?_⟩,⟨sol_upper.reduce ?_,constant,constant_pos,?_⟩,
    ⟨sol_upper.reduce (Eventually.of_forall fun n => Nat.cast_le.mpr
      (Gates.ordinary ext (solve_work n)).le),constant,constant_pos,?_⟩,
    ⟨inv_upper.reduce (Eventually.of_forall fun n => Nat.cast_le.mpr
      (Gates.ordinary ext (inversion_work n)).le),constant,constant_pos,?_⟩⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [coordinateCost,dif_pos hn]
    exact Nat.cast_le.mpr (Gates.ordinary ext (fixed_work _ _)).le
  · filter_upwards [eventually_ge_atTop 3] with n hn
    rw [coordinateCost,dif_pos (by omega : 0 < n)]
    exact (finite_square ps hn _ ext).1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [oneSolveCost,dif_pos hn]
    exact Nat.cast_le.mpr (Gates.ordinary ext (first_work _)).le
  · filter_upwards [eventually_ge_atTop 3] with n hn
    rw [oneSolveCost,dif_pos (by omega : 0 < n)]
    exact (finite_square ps hn _ ext).2
  · filter_upwards [eventually_ge_atTop 3] with n hn
    let i : Fin n := ⟨0,by omega⟩
    have h := first_of_solve i (Gates.optimal ext (solve_work n))
    exact (finite_square ps hn i ext).2.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.le) constant_pos.le)
  · filter_upwards [eventually_ge_atTop 3] with n hn
    let i : Fin n := ⟨0,by omega⟩
    have h : firstCost ext i ≤ inverseCost ext n :=
      ((Gates.optimal ext (inversion_work n)).view (fun _ : Unit => (i,i))).le
    exact (finite_square ps hn i ext).2.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) constant_pos.le)

end MatrixComplexity.RidgePrediction
