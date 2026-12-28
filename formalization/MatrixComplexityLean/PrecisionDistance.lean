import MatrixComplexityLean.PrecisionHeight

/-! # Quantitative separation of a rational point by an integer polynomial -/

noncomputable section
namespace MatrixComplexity.AttentionPrecision

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology

variable {X I J Y Z K : Type} {n m d h k l r s t a b : ℕ} {ε η δ : ℝ}

open RidgePrediction
namespace Hessian

variable {M D A T p : ℕ}

theorem sub_powers {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (he : ‖x-y‖ ≤ ε)
    (n : ℕ) : ‖x^n-y^n‖ ≤ n*ε := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show x^n*x-y^n*y=(x^n-y^n)*x+y^n*(x-y) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have hp : ‖y^n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hx (norm_nonneg (x^n-y^n)),
      mul_le_mul_of_nonneg_right hp (norm_nonneg (x-y))]

theorem sub_products (S : Finset Y) (x y : Y → ℂ)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) (he : ∀ i, ‖x i-y i‖ ≤ ε) :
    ‖(∏ i ∈ S, x i) - ∏ i ∈ S, y i‖ ≤ S.card * ε := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let a := ∏ i ∈ S, x i
    let b := ∏ i ∈ S, y i
    have hb : ‖b‖ ≤ 1 := by
      rw [show b = _ from rfl,norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hy j)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,
      show x i*a-y i*b=x i*(a-b)+(x i-y i)*b by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    calc
      _ ≤ 1 * (S.card*ε) + ε * 1 := add_le_add
        (mul_le_mul (hx i) ih (norm_nonneg _) zero_le_one)
        (mul_le_mul (he i) hb (norm_nonneg _) ((norm_nonneg _).trans (he i)))
      _ = _ := by push_cast; ring

variable [Fintype Y] {S : Finset (Y →₀ ℕ)} {z : S → ℤ}

theorem test_variation (hc : Fintype.card Y ≤ M) (hs : Fintype.card S ≤ A)
    (hu : ∀ i : S, ∀ j, i.val j ≤ D) (hz : ∀ i, |z i| ≤ (↑T : ℤ))
    {x y : Y → ℂ} (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (hε : 0 ≤ ε) (he : ∀ i, ‖x i-y i‖ ≤ ε) :
    ‖test S z x - test S z y‖ ≤ (↑(A * T * M * D) : ℝ) * ε := by
  unfold test
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : S, (T:ℝ)*(M*(D*ε)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub,norm_mul]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
      · rw [Complex.norm_intCast]
        exact_mod_cast hz i
      · apply (sub_products Finset.univ (fun j => x j ^ i.val j) (fun j => y j ^ i.val j)
          (fun j => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx j))
          (fun j => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hy j))
          (ε:=(D:ℝ)*ε) (fun j => (sub_powers (hx j) (hy j) (he j) _).trans
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hu i j) hε))).trans
        rw [Finset.card_univ]
        gcongr
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      push_cast
      simp only [mul_assoc]
      gcongr

theorem test_scaled {V : ℕ} {x : Y → ℂ} (hu : ∀ i : S, ∀ j, i.val j ≤ D)
    (hv : ∀ j, ∃ v : ℤ, x j * V = (v:ℂ)) :
    ∃ z' : ℤ, test S z x * (V:ℂ)^(Fintype.card Y * D) = (z':ℂ) := by
  choose v hw using hv
  let a (i : S) (j : Y) := v j ^ i.val j * (V:ℤ)^(D-i.val j)
  have ha (i : S) (j : Y) : x j ^ i.val j * (V:ℂ)^D = (a i j:ℂ) := by
    unfold a
    push_cast
    rw [← hw,mul_pow,mul_assoc,← pow_add,Nat.add_sub_of_le (hu i j)]
  refine ⟨∑ i, z i * ∏ j, a i j,?_⟩
  rw [test,Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc,feature,show (V:ℂ)^(Fintype.card Y * D) = ∏ _ : Y, (V:ℂ)^D by
    rw [Finset.prod_const,Finset.card_univ,← pow_mul,mul_comm],← Finset.prod_mul_distrib]
  simp only [ha]

theorem test_lower {V : ℕ} {x : Y → ℂ} (hu : ∀ i : S, ∀ j, i.val j ≤ D)
    (hp : 0 < V) (hv : ∀ j, ∃ v : ℤ, x j * V = (v:ℂ)) (hne : test S z x ≠ 0) :
    1 ≤ ‖test S z x‖ * (V:ℝ)^(Fintype.card Y * D) := by
  obtain ⟨a,ha⟩ := test_scaled (z:=z) hu hv
  have hn : a ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at ha
    exact mul_ne_zero hne (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne')) ha
  have hb : (1:ℝ) ≤ ‖(a:ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast show (1:ℤ) ≤ |a| from Int.add_one_le_iff.mpr (abs_pos.mpr hn)
  rw [← ha,norm_mul,norm_pow,Complex.norm_natCast] at hb
  exact hb

end Hessian

end MatrixComplexity.AttentionPrecision
