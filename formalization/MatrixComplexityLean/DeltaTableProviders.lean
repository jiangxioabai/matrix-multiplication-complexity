import MatrixComplexityLean.DeltaAsymptoticProviders

/-!
# Depth-constrained product and inverse costs for Table 2

Use the cheapest division-free multiplication circuit within a common
logarithmic depth bound. A binary rank-power circuit witnesses that the
set is inhabited for every shape. The shared phase also forms the
strictly lower matrix to be inverted. Its row scalings are included in
the inversion budget and do not affect the exponent.
-/

noncomputable section
namespace MatrixComplexity.DeltaRule
open Filter AsymptoticCosts RectangularRankPowerProgram

abbrev Product (a b c : ℕ) := MatrixProductCircuit (Fin a) (Fin b) (Fin c)

def tableDepth (u : ℕ) := 1 + Nat.clog 2 u *
  RankProductProgram.stepDepth (Fin 2) (Fin 2) (Fin 2) (Fin 8)

def tableProductSet (u a b c : ℕ) : Set ℕ :=
  {w | ∃ P : Product a b c, P.depthBound ≤ tableDepth u ∧ P.program.arithmeticCount = w}

def tableProductCost (u a b c : ℕ) := sInf (tableProductSet u a b c)

theorem tableProduct_mem {u a b c : ℕ} (ha : a ≤ u) (hb : b ≤ u) (hc : c ≤ u) :
    ∃ P : Product a b c, P.depthBound ≤ tableDepth u ∧
      P.program.arithmeticCount = tableProductCost u a b c := by
  have h := Nat.le_pow_clog (by decide : 1 < (2:ℕ)) u
  let P := restrictThreeCircuit (entrywiseRectangularCoefficients 2 2 2)
    (ha.trans h) (hb.trans h) (hc.trans h)
  have hn : (tableProductSet u a b c).Nonempty := ⟨_,P,le_rfl,rfl⟩
  exact csInf_mem hn

def tableInverseDepth (r : ℕ) := 70 * (Nat.clog 2 r * Nat.clog 2 r)

def tableInverseSet (r : ℕ) : Set ℕ :=
  {w | ∀ n ≤ r, ∃ P : UnitLowerInverseCircuit n,
    P.depthBound ≤ tableInverseDepth r ∧ n*n + P.program.arithmeticCount ≤ w}

def tableInverseCost (r : ℕ) := sInf (tableInverseSet r)

private def binaryProduct : PowerTwoMultiplicationProvider :=
  fun k => restrictThreeCircuit (k := k) (entrywiseRectangularCoefficients 2 2 2)
    le_rfl le_rfl le_rfl

theorem tableInverse_mem (r : ℕ) : tableInverseCost r ∈ tableInverseSet r := by
  have hd (k : ℕ) : (binaryProduct k).toMatrixProgram.depthBound ≤ 17 * (k+1) := by
    change 1 + k * RankProductProgram.stepDepth (Fin 2) (Fin 2) (Fin 2) (Fin 8) ≤ _
    have h : RankProductProgram.stepDepth (Fin 2) (Fin 2) (Fin 2) (Fin 8) ≤ 17 := by
      simp only [RankProductProgram.stepDepth,RankBlockCircuit.inputDepth,
        Fintype.card_prod,Fintype.card_fin]
      decide
    have := Nat.mul_le_mul_left k h
    omega
  let P := paddedUnitLowerInverseCircuit binaryProduct
  let W (n : ℕ) := n*n + (P n).program.arithmeticCount
  apply csInf_mem
  refine ⟨(Finset.range (r+1)).sup W,?_⟩
  intro n hn
  refine ⟨P n,?_,Finset.le_sup (f := W) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))⟩
  have hlog := Nat.clog_mono_right 2 hn
  exact (paddedInverse_depthBound_le binaryProduct 17 hd n).trans
    (Nat.mul_le_mul (by decide : 2 * 17 + 1 ≤ 70) (Nat.mul_le_mul hlog hlog))

/-- The inversion and its row-scaled input formation have the square
work upper exponent, with a uniform quadratic logarithmic depth cap. -/
theorem tableInverse_admissible :
    Admissible (fun r => (tableInverseCost r:ℝ)) (rectangularRankExponent 1) := by
  intro ε hε
  let e := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  let τ := rectangularRankExponent 1 + e
  have ht : 2 ≤ τ := (two_le_rectangularRankExponent zero_le_one).trans
    (le_add_of_nonneg_right he.le)
  obtain ⟨mul,A,_,ha,_,hw,_,hshift⟩ :=
    exists_powerTwoMultiplicationProvider_near_squareExponent he
  obtain ⟨s,hs⟩ := hshift (min_le_right _ _)
  let B := (2*A+1) * (2:ℝ)^τ
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B+2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop s,eventually_ge_atTop (1:ℕ)] with r hr hr₁
  let C := (1+B) * (r:ℝ)^τ
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr₁
  have hC : 0 ≤ C := by unfold C; positivity
  have h : ⌈C⌉₊ ∈ tableInverseSet r := by
    intro n hn
    let P := paddedUnitLowerInverseCircuit mul n
    refine ⟨P,paddedInverse_depthBound_le_of_squareBase mul hr hn hs,?_⟩
    have hn' : (n:ℝ) ≤ r := by exact_mod_cast hn
    have h0 : 0 ≤ τ := (by norm_num : (0:ℝ) ≤ 2).trans ht
    have hi : (P.toMatrixProgram.workBound : ℝ) ≤ B * (r:ℝ)^τ := by
      by_cases ho : 0 < n
      · exact (paddedInverse_workBound_le mul ha.le ht hw n ho).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hn' h0) hB.le)
      · have : n = 0 := by omega
        subst n
        change ((0:ℕ):ℝ) ≤ _
        rw [Nat.cast_zero]
        positivity
    have hsquare : ((n*n:ℕ):ℝ) ≤ (r:ℝ)^τ := by
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hr' ht)
      rw [Real.rpow_two,pow_two,Nat.cast_mul]
      exact mul_self_le_mul_self (Nat.cast_nonneg _) hn'
    apply (Nat.cast_le (α := ℝ)).mp
    refine le_trans ?_ (Nat.le_ceil C)
    rw [Nat.cast_add]
    exact (add_le_add hsquare ((Nat.cast_le.mpr P.toMatrixProgram.work_le).trans hi)).trans_eq
      (by dsimp [C]; ring)
  have hmin : tableInverseCost r ≤ ⌈C⌉₊ := csInf_le (OrderBot.bddBelow _) h
  calc
    _ ≤ (⌈C⌉₊:ℝ) := Nat.cast_le.mpr hmin
    _ ≤ C+1 := (Nat.ceil_lt_add_one hC).le
    _ ≤ (B+2) * (r:ℝ)^τ := by
      dsimp only [C]
      linarith [Real.one_le_rpow hr' (show 0 ≤ τ by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr'
      (add_le_add_right (min_le_left _ _) _)) (by positivity)

end MatrixComplexity.DeltaRule
