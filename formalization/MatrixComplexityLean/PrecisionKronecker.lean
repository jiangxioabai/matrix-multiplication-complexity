import MatrixComplexityLean.PrecisionDigits
import MatrixComplexityLean.PrecisionHeight

/-! # Clearing row denominators and locating a nonzero lowest coefficient -/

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

def divisor (b : ℕ) (q : Rows n m) : ℂ[X] :=
  2 * (1 + ∑ j : Fin m, Polynomial.X ^ place b (q.1,j))^2

def numerator (E b : ℕ) (u : Rows n m →₀ ℕ) : ℂ[X] :=
  ∏ i, Polynomial.C ((-1 : ℂ)^u i) * divisor b i ^ (E-u i)

def cleared (E b : ℕ) (Q : MvPolynomial (Rows n m) ℂ) : ℂ[X] :=
  ∑ u ∈ Q.support, Polynomial.C (Q.coeff u) * numerator E b u * Polynomial.X ^ index b u

theorem const_num (hb : 0 < b) (E : ℕ) (u : Rows n m →₀ ℕ) :
    constantCoeff (numerator E b u) ≠ 0 := by
  have h (q : Rows n m) : constantCoeff (divisor b q) = 2 := by
    have hp (j : Fin m) : 0 < place b (q.1,j) := pow_pos hb _
    simp only [divisor,map_mul,map_ofNat,map_pow,map_add,map_one,map_sum]
    simp [zero_pow (hp _).ne']
  simp only [numerator,map_prod,map_mul,map_pow,h,constantCoeff_apply,coeff_C_zero]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => by simp

theorem cleared_ne {Q : MvPolynomial (Rows n m) ℂ} (hb : E < b)
    (hd : Q.totalDegree ≤ E) (hn : Q ≠ 0) : cleared E b Q ≠ 0 := by
  classical
  have hl (u) (hu : u ∈ Q.support) (i) : u i < b :=
    ((MvPolynomial.monomial_le_degreeOf i hu).trans
      ((MvPolynomial.degreeOf_le_totalDegree _ _).trans hd)).trans_lt hb
  obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image Q.support (index b)
    (by simpa [Finset.nonempty_iff_ne_empty] using hn)
  intro h
  have he := congrArg (fun p : ℂ[X] => p.coeff (index b u)) h
  simp only [cleared,Polynomial.finset_sum_coeff,coeff_zero] at he
  rw [Finset.sum_eq_single_of_mem u hu] at he
  · rw [coeff_mul_X_pow',if_pos le_rfl,Nat.sub_self,mul_coeff_zero,coeff_C_zero] at he
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hu)
      (const_num (by omega) E u) he
  · intro v hv hne
    have hlt : index b u < index b v :=
      lt_of_le_of_ne (hmin v hv) fun heq => hne (index_inj (hl _ hv) (hl _ hu) heq.symm)
    rw [coeff_mul_X_pow',if_neg (not_le.mpr hlt)]

theorem place_le (hb : 0 < b) (hk : n*m ≤ M) (q : Rows n m) : place b q ≤ b^M :=
  Nat.pow_le_pow_right hb ((finProdFinEquiv q).isLt.le.trans hk)

theorem divisor_degree (hb : 0 < b) (hk : n*m ≤ M) (q : Rows n m) :
    (divisor b q).natDegree ≤ 2*b^M := by
  apply natDegree_mul_le.trans
  have h2 : (2:ℂ[X]).natDegree = 0 := by simp
  rw [h2,zero_add]
  apply (natDegree_pow_le).trans
  apply Nat.mul_le_mul_left
  apply (natDegree_add_le _ _).trans
  apply max_le (by simp)
  exact natDegree_sum_le_of_forall_le _ _ fun j _ => by
    rw [natDegree_X_pow]
    exact place_le hb hk _

theorem cleared_degree {Q : MvPolynomial (Rows n m) ℂ} (hb : 0 < b)
    (hd : Q.totalDegree ≤ E) (hk : n*m ≤ M) :
    (cleared E b Q).natDegree ≤ M * (E*(2*b^M)) + M * (b^M*E) := by
  apply natDegree_sum_le_of_forall_le
  intro u hu
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  refine Nat.add_le_add ?_ ?_
  · apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    apply (natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ _ : Rows n m, E * (2 * b^M) := by
        refine Finset.sum_le_sum fun q _ => natDegree_mul_le.trans ?_
        rw [natDegree_C,zero_add]
        exact (natDegree_pow_le).trans (Nat.mul_le_mul (Nat.sub_le _ _) (divisor_degree hb hk _))
      _ ≤ _ := by simpa [Rows] using Nat.mul_le_mul_right (E * (2 * b^M)) hk
  · calc
      _ ≤ ∑ _ : Rows n m, b^M * E := Finset.sum_le_sum fun q _ =>
        Nat.mul_le_mul (place_le hb hk _) ((MvPolynomial.monomial_le_degreeOf q hu).trans
          ((MvPolynomial.degreeOf_le_totalDegree _ _).trans hd))
      _ ≤ _ := by simpa [Rows] using Nat.mul_le_mul_right (b^M * E) hk

theorem cleared_eval {Q : MvPolynomial (Rows n m) ℂ} (hd : Q.totalDegree ≤ E)
    (t : ℂ) (B : Rows n m → ℂ) (hB : ∀ q, B q * (divisor b q).eval t = -(t^place b q)) :
    (cleared E b Q).eval t =
      MvPolynomial.eval B Q * ∏ q : Rows n m, (divisor b q).eval t ^ E := by
  classical
  change _ = MvPolynomial.eval₂ (RingHom.id ℂ) B Q * _
  rw [MvPolynomial.eval₂_eq',Finset.sum_mul,cleared,eval_finsetSum]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [eval_mul,eval_C,numerator,eval_prod,eval_pow,eval_X,RingHom.id_apply,
    index,← Finset.prod_pow_eq_pow_sum,mul_assoc]
  apply congrArg (Q.coeff u * ·)
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  have h := (MvPolynomial.monomial_le_degreeOf q hu).trans
    ((MvPolynomial.degreeOf_le_totalDegree _ _).trans hd)
  rw [pow_mul,show (divisor b q).eval t ^ E =
    (divisor b q).eval t ^ (u q + (E-u q)) by rw [Nat.add_sub_of_le h],
    pow_add,← mul_assoc (B q ^ u q),← mul_pow,hB,neg_eq_neg_one_mul,mul_pow]
  ring

theorem some_value (P : ℂ[X]) (hp : P ≠ 0) (hd : P.natDegree ≤ L)
    (x : Fin (L+1) → ℂ) (hx : Function.Injective x) : ∃ i, P.eval (x i) ≠ 0 := by
  classical
  by_contra! he
  have h : (Finset.univ.image x).card ≤ P.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro t ht
    change t ∈ Finset.univ.image x at ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact (Polynomial.mem_roots hp).mpr (he i)
  rw [Finset.card_image_of_injective _ hx,Finset.card_univ,Fintype.card_fin] at h
  omega

end Hessian

end MatrixComplexity.AttentionPrecision
