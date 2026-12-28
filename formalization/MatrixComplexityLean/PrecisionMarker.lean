import MatrixComplexityLean.PrecisionDigits

/-! # Rational exponential weights with bounded rank-one log scores -/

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

open Real
variable {L R : ℕ}

def weight (u : Data (Fin n)) (w : Data (Fin m)) (q : Rows n m) := exp (u q.1 * w q.2)
def marker (u : Data (Fin n)) (w : Data (Fin m)) (q : Rows n m) :=
  -weight u w q / (2*(1 + ∑ j, weight u w (q.1,j))^2)

theorem marker_abs (u : Data (Fin n)) (w : Data (Fin m)) (q : Rows n m) :
    |marker u w q| ≤ 1/2 := by
  have hz (i : Rows n m) : 0 < weight u w i := exp_pos _
  have h : weight u w q ≤ ∑ j, weight u w (q.1,j) :=
    Finset.single_le_sum (f:=fun j => weight u w (q.1,j)) (fun _ _ => (hz _).le)
      (Finset.mem_univ q.2)
  have ha := hz q
  have hh : 0 < ∑ j, weight u w (q.1,j) := ha.trans_le h
  unfold marker
  rw [abs_div,abs_neg,abs_of_pos ha,abs_of_pos (by positivity),div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (∑ j, weight u w (q.1,j))]

def sample (R i : ℕ) : ℝ := (↑R + ↑i) / (R : ℝ)

theorem sample_inj (hr : 0 < R) : Function.Injective (sample R) := by
  intro i j h
  have h' : (R:ℝ) + i = R + (j:ℝ) := (div_left_inj' (by positivity : (R:ℝ) ≠ 0)).mp h
  exact_mod_cast add_left_cancel h'

theorem sample_log (hl : 0 < L) {i : ℕ} (hi : i ≤ L) :
    0 ≤ log (sample (8*L^2) i) ∧ log (sample (8*L^2) i) ≤ 1/(8*(L:ℝ)) := by
  unfold sample
  push_cast
  have h : (1 : ℝ) ≤ (8*L^2+i)/(8*L^2) := (one_le_div (by positivity)).mpr (by linarith)
  refine ⟨log_nonneg h,(Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h)).trans ?_⟩
  have hi' : (i:ℝ) ≤ L := by exact_mod_cast hi
  field_simp
  nlinarith

theorem slopes (hb : 0 < b) (hk : n*m ≤ M) (hm : m ≤ M)
    (hl : b^M*b^M ≤ L) {i : ℕ} (hi : i ≤ L) :
    ∃ (u : Data (Fin n)) (w : Data (Fin m)), (∀ j, |u j| ≤ 1/2) ∧ (∀ j, |w j| ≤ 1/2) ∧
      ∀ q, weight u w q = (sample (8*L^2) i)^place b q := by
  let t := sample (8*L^2) i
  let c := (b:ℝ)^M
  have hc : 0 < c := by unfold c; positivity
  have hL : 0 < L := (show 0 < b^M*b^M by positivity).trans_le hl
  have hL' : c*c ≤ (L:ℝ) := by unfold c; exact_mod_cast hl
  have ht : 0 < t := by unfold t sample; positivity
  obtain ⟨h0,h1⟩ := sample_log hL hi
  change 0 ≤ log t at h0
  change log t ≤ 1/(8*(L:ℝ)) at h1
  have h2 : (1:ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨fun i => (b:ℝ)^(m*i.val)/(2*c), fun j => 2*c*(b:ℝ)^j.val*log t,?_,?_,?_⟩
  · intro j
    have hj : m*j.val ≤ M := (Nat.mul_le_mul_left m j.isLt.le).trans (by rwa [mul_comm])
    have ha : (b:ℝ)^(m*j.val) ≤ c := pow_le_pow_right₀ h2 hj
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    linarith
  · intro j
    rw [abs_of_nonneg (by positivity)]
    have ha : (b:ℝ)^j.val ≤ c := pow_le_pow_right₀ h2 (j.isLt.le.trans hm)
    calc
      _ ≤ 2*c*c*(1/(8*(L:ℝ))) := by dsimp only; gcongr
      _ ≤ 1/2 := by rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
  · intro q
    unfold weight
    change exp _ = t ^ _
    conv_rhs => rw [← exp_log ht,← Real.exp_nat_mul]
    apply congrArg Real.exp
    rw [place_factored]
    push_cast
    field_simp

theorem num_weight {i : ℕ} (hr : 0 < R) (he : k ≤ L) :
    sample R i ^ k * (↑(R^L) : ℝ) = ↑((R+i)^k * R^(L-k)) := by
  unfold sample
  push_cast
  rw [div_pow,show (R:ℝ)^L = R^k * (R:ℝ)^(L-k) by rw [← pow_add,Nat.add_sub_of_le he]]
  field_simp

end Hessian

end MatrixComplexity.AttentionPrecision
