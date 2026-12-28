import MatrixComplexityLean.HigherFinite

/-! # Sharp Strassen bounds uniformly over widths and at fixed power scales -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}

open DeltaRule AsymptoticCosts

variable {α β γ τ : ℝ}

def square := rankOmega 1 1 1
def strassenExponent (α : ℝ) := max square (rankOmega 1 α 1)

theorem n_upper : NatUpper (fun n => n) 1 := PowerGrowth.nat.upper

theorem square_min : 1+1 ≤ square := (omega_pairs zero_le_one zero_le_one zero_le_one).1

theorem work_upper (ha : 0 ≤ α) :
    NatUpper (fun n => strassenWork n (side α n)) (strassenExponent α) := by
  have h₁ : NatUpper (fun n => rectWork n (side α n) n) (rankOmega 1 α 1) := by
    have h := weighted_work_upper zero_le_one ha zero_le_one
    rwa [show weightedWork 1 α 1 = fun n => (rectWork n (side α n) n:ℝ) by
      funext n; simp [weightedWork]] at h
  have h₂ : NatUpper squared square := by
    have h := weighted_work_upper zero_le_one zero_le_one zero_le_one
    rwa [show weightedWork 1 1 1 = fun n => (squared n:ℝ) by funext n; simp [weightedWork,squared]] at h
  have h₃ : NatUpper (side α) α := (side_growth ha).upper
  have h₄ := (n_upper.mul h₃).weaken (omega_pairs zero_le_one ha zero_le_one).1
  have h₅ := (n_upper.mul n_upper).weaken square_min
  have h₆ : NatUpper (fun n => need .strassen n) square := by
    apply (h₅.scale 4).reduce
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [need]
    exact (Nat.sub_le _ _).trans (by nlinarith)
  have h₇ := (((h₄.scale 2).add h₁).scale 3).weaken (le_max_right square _)
  have h₈ := (((h₆.add (h₅.add (h₂.scale 2))).add (h₅.scale 5)).add
    (n_upper.weaken (by linarith [square_min]))).weaken (le_max_left _ (rankOmega 1 α 1))
  apply (h₇.add h₈).reduce
  filter_upwards with n
  unfold strassenWork edgeWork normalWork
  exact le_of_eq (by ring)

theorem square_lower [NeZero d] {U : Set (Data (Input n d))}
    (hn : 2 ≤ n) (ho : IsOpen U) (hu : U.Nonempty)
    (h : EAC U (attention .strassen) s) : (n:ℝ)^square ≤ 4608*(s:ℝ) := by
  have hr := weighted_exact_lower zero_le_one zero_le_one zero_le_one (show 1 < n from hn)
  simp only [weightedRank,side_unit] at hr
  exact hr.trans (by exact_mod_cast (finite_lower hn ho hu h).1)

theorem strassen_lower {U : Set (Data (Input n (side α n)))}
    (ha : 0 ≤ α) (hn : 2 ≤ n) (ho : IsOpen U) (hu : U.Nonempty)
    (h : EAC U (attention .strassen) s) :
    (n:ℝ)^strassenExponent α ≤ 4608*(s:ℝ) := by
  letI : NeZero (side α n) := ⟨(side_pos α (by omega : 0 < n)).ne'⟩
  unfold strassenExponent
  rcases le_total square (rankOmega 1 α 1) with he|he
  · rw [max_eq_right he]
    have hr := weighted_exact_lower zero_le_one ha zero_le_one (show 1 < n from hn)
    simp only [weightedRank,side_unit] at hr
    exact hr.trans (by exact_mod_cast ((finite_lower hn ho hu h).2.trans
      (Nat.mul_le_mul_right s (by decide : 4 ≤ 4608))))
  · rw [max_eq_left he]; exact square_lower hn ho hu h

theorem strassen_power (ha : 0 ≤ α) :
    SharpGrowth (fun n => (size .strassen n (side α n):ℝ)) (strassenExponent α) := by
  refine ⟨NatUpper.reduce (work_upper ha) ?_,4608,by norm_num,?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    letI : NeZero n := ⟨hn.ne'⟩
    exact size_le (strassen_circuit _ _).eac
  · filter_upwards [eventually_ge_atTop 2] with n hn
    letI : NeZero n := ⟨by omega⟩
    exact strassen_lower ha hn isOpen_univ univ_nonempty (attained _ _ _)

theorem strassen_uniform (w : ℕ → ℕ)
    (hw : ∀ᶠ n in atTop, 1 ≤ w n ∧ w n ≤ n) :
    SharpGrowth (fun n => (size .strassen n (w n):ℝ)) square := by
  have h : NatUpper (fun n => strassenWork n n) square := by
    simpa [strassenExponent,square] using work_upper zero_le_one
  refine ⟨NatUpper.reduce h ?_,4608,by norm_num,?_⟩
  · filter_upwards [hw] with n hn
    letI : NeZero n := ⟨by omega⟩
    apply (size_le (strassen_circuit n (w n)).eac).trans
    unfold strassenWork edgeWork
    have he := rectWork_mono (le_rfl (a:=n)) hn.2 (le_rfl (a:=n))
    have hm := Nat.mul_le_mul_left (2*n) hn.2
    omega
  · filter_upwards [hw,eventually_ge_atTop 2] with n hw' hn
    letI : NeZero n := ⟨by omega⟩
    letI : NeZero (w n) := ⟨by omega⟩
    exact square_lower hn isOpen_univ univ_nonempty (attained _ n (w n))

end MatrixComplexity.TensorAttention
