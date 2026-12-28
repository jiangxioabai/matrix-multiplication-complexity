import MatrixComplexityLean.PrecisionMarker
import MatrixComplexityLean.PrecisionKronecker

/-! # Controlling the common denominator of a rational marker -/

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

open Polynomial
variable {E L : ℕ}

def den (M U : ℕ) := (2*((1 + M*3)*U)^2)^M

theorem denominator (hn : n ≤ M) (hm : m ≤ M) {U : ℕ} (hu : 0 < U)
    (u : Data (Fin n)) (w : Data (Fin m)) (ha : ∀ j, |u j| ≤ 1/2)
    (hb : ∀ j, |w j| ≤ 1/2) (hz : ∀ q, ∃ z : ℕ, weight u w q * U = z) :
    ∃ V : ℕ, 0 < V ∧ V ≤ den M U ∧ ∀ q, ∃ v : ℤ, marker u w q * V = v := by
  classical
  choose z h using hz
  have h3 (q : Rows n m) : z q ≤ 3 * U := by
    have he : u q.1 * w q.2 ≤ 1/2 :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans ((mul_le_mul (ha _) (hb _)
        (abs_nonneg _) (by norm_num)).trans (by norm_num)))
    have hw : weight u w q ≤ 3 :=
      (Real.exp_le_exp.mpr he).trans ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
    have ht : (z q:ℝ) ≤ 3*(U:ℝ) := by rw [← h]; gcongr
    exact_mod_cast ht
  let d (i : Fin n) := U + ∑ j, z (i,j)
  let D (i : Fin n) := 2 * d i ^ 2
  have hpos (i) : 0 < D i := by unfold D d; positivity
  refine ⟨∏ i, D i, Finset.prod_pos (fun i _ => hpos i),?_,?_⟩
  · unfold den
    calc
      _ ≤ ∏ _ : Fin n, 2*((1 + M*3)*U)^2 := by
        apply Finset.prod_le_prod'
        intro i _
        have hd : d i ≤ (1 + M*3)*U := by
          unfold d
          rw [add_mul,one_mul,mul_assoc]
          apply Nat.add_le_add_left
          calc
            _ ≤ ∑ _ : Fin m, 3*U := Finset.sum_le_sum fun _ _ => h3 _
            _ ≤ _ := by simpa using Nat.mul_le_mul_right (3*U) hm
        unfold D
        gcongr
      _ ≤ _ := by
        rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
        exact Nat.pow_le_pow_right (by positivity) hn
  · intro q
    have hd : (d q.1 : ℝ) = (1 + ∑ j, weight u w (q.1,j)) * U := by
      unfold d
      push_cast
      simp only [add_mul,one_mul,Finset.sum_mul,h]
    have hs : 0 < 1 + ∑ j, weight u w (q.1,j) := by unfold weight; positivity
    refine ⟨-↑(z q * U * ∏ i ∈ Finset.univ.erase q.1, D i),?_⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q.1)]
    simp only [Nat.cast_mul,Int.cast_neg,Int.cast_natCast,Int.cast_mul,Int.cast_ofNat,← h q,← mul_assoc,← neg_mul]
    unfold marker D
    push_cast
    rw [hd]
    field_simp
    <;> ring

theorem rational_marker (hn : n ≤ M) (hm : m ≤ M) (hk : n*m ≤ M)
    {Q : MvPolynomial (Rows n m) ℂ} (hd : Q.totalDegree ≤ E) (hnz : Q ≠ 0)
    (hb : E < b) (hl : b^M*b^M ≤ L) (hl' : M * (E*(2*b^M)) + M * (b^M*E) ≤ L) :
    ∃ (u : Data (Fin n)) (w : Data (Fin m)) (V : ℕ), (∀ j, |u j| ≤ 1/2) ∧
      (∀ j, |w j| ≤ 1/2) ∧ 0 < V ∧ V ≤ den M ((8*L^2)^L) ∧
      (∀ q, ∃ v : ℤ, marker u w q * V = v) ∧
      MvPolynomial.eval (fun q => (marker u w q:ℂ)) Q ≠ 0 := by
  have hb0 : 0 < b := by omega
  have hL := (show 0 < b^M*b^M by positivity).trans_le hl
  let R := 8*L^2
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨i,hi⟩ := some_value (cleared E b Q) (cleared_ne hb hd hnz)
    ((cleared_degree hb0 hd hk).trans hl') (fun j => (sample R j.val : ℂ))
    (fun _ _ he => Fin.ext (sample_inj hr (Complex.ofReal_injective he)))
  obtain ⟨u,w,hu,hw,hz⟩ := slopes hb0 hk hm hl (i:=i.val) (by omega)
  have hz' (q : Rows n m) : ∃ z : ℕ, weight u w q * ↑(R^L) = z := by
    rw [hz]
    exact ⟨_,num_weight hr ((place_le hb0 hk q).trans
      ((Nat.le_mul_of_pos_right _ (by positivity)).trans hl))⟩
  obtain ⟨V,hv,hV,hy⟩ := denominator hn hm (by positivity) u w hu hw hz'
  refine ⟨u,w,V,hu,hw,hv,hV,hy,?_⟩
  have ht (q : Rows n m) : (marker u w q:ℂ) * (divisor b q).eval (sample R i.val:ℂ) =
      -((sample R i.val:ℂ)^place b q) := by
    have hp : 0 < 1 + ∑ j, weight u w (q.1,j) := by unfold weight; positivity
    have he : marker u w q * (2*(1 + ∑ j, weight u w (q.1,j))^2) = -weight u w q :=
      div_mul_cancel₀ _ (by positivity)
    have he' := congrArg Complex.ofReal he
    simp only [hz,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sum,
      Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_pow] at he'
    simpa only [divisor,eval_mul,eval_ofNat,eval_pow,eval_add,eval_one,
      eval_finsetSum,eval_X] using he'
  rw [cleared_eval hd _ _ ht] at hi
  exact left_ne_zero_of_mul hi

end Hessian

end MatrixComplexity.AttentionPrecision
