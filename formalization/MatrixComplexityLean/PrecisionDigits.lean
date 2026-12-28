import MatrixComplexityLean.PrecisionImage

/-! # Injective exponents with factored row and column slopes -/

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

def place (b : ℕ) (q : Rows n m) := b ^ (finProdFinEquiv q).val

theorem place_factored (b : ℕ) (q : Rows n m) :
    place b q = b^(m*q.1.val) * b^q.2.val := by
  unfold place
  change _ ^ (q.2.val + m*q.1.val) = _
  rw [add_comm,pow_add]

theorem digits {u v : Fin k → ℕ} (hu : ∀ i, u i < b) (hv : ∀ i, v i < b)
    (he : (∑ i, b^i.val*u i) = ∑ i, b^i.val*v i) : u = v := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    simp only [Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,
      pow_succ',mul_assoc,← Finset.mul_sum] at he
    have h0 := congrArg (· % b) he
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hu _),Nat.mod_eq_of_lt (hv _)] at h0
    have h1 := ih (fun i => hu i.succ) (fun i => hv i.succ)
      (Nat.eq_of_mul_eq_mul_left ((Nat.zero_le _).trans_lt (hu 0))
        (Nat.add_left_cancel (h0 ▸ he : v 0 + _ = v 0 + _)))
    funext i
    refine Fin.cases h0 (fun j => congrFun h1 j) i

def index (b : ℕ) (u : Rows n m →₀ ℕ) := ∑ q, place b q * u q

theorem index_inj {u v : Rows n m →₀ ℕ} (hu : ∀ i, u i < b) (hv : ∀ i, v i < b)
    (he : index b u = index b v) : u = v := by
  let e : Rows n m ≃ Fin (n*m) := finProdFinEquiv
  have h := digits (fun i => hu (e.symm i)) (fun i => hv (e.symm i)) (by
    rw [← e.sum_comp,← e.sum_comp (fun i => b^i.val*v (e.symm i))]
    simp only [Equiv.symm_apply_apply]
    exact he)
  exact Finsupp.ext fun i => by simpa using congrFun h (e i)

end Hessian

end MatrixComplexity.AttentionPrecision
