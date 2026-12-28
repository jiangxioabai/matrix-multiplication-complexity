import MatrixComplexityLean.PrecisionSiegel
import MatrixComplexityLean.PrecisionImage

/-! # Integer equations for the image of a positive polynomial circuit -/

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

open MvPolynomial

/-- Affine degree inequalities (Bézout on the graph, projection and
equations of a variety of given degree). -/
def Heintz : Prop :=
  ∀ (U V : Type) [Fintype U] [Fintype V] (F : V → MvPolynomial U ℂ) (M : ℕ),
    1 ≤ M → (∀ i, (F i).totalDegree ≤ M) → ∀ x : V → ℂ,
    ¬ InZariskiClosure (Set.range fun c => fun i => eval c (F i)) x →
    ∃ P : MvPolynomial V ℂ, P.totalDegree ≤ M ^ Fintype.card V ∧
      (∀ c, eval (fun i => eval c (F i)) P = 0) ∧ eval x P ≠ 0

def Formula.positive (p : ℕ) : Formula → MvPolynomial (Fin p) ℕ
  | .zero => 0
  | .one => 1
  | .slot i => if h : i < p then MvPolynomial.X ⟨i,h⟩ else 0
  | .add a b => a.positive p + b.positive p
  | .mul a b => a.positive p * b.positive p

theorem Formula.positive_eval (f : Formula) (c : Fin p → ℂ) :
    eval₂Hom (Nat.castRingHom ℂ) c (f.positive p) = eval c (f.poly p) := by
  induction f with
  | zero | one => simp [positive,poly]
  | slot i => by_cases h : i < p <;> simp [positive,poly,h]
  | add a b ha hb | mul a b ha hb => simp only [positive,poly,map_add,map_mul,ha,hb]

theorem Formula.ones (f : Formula) (p : ℕ) :
    eval (fun _ => 1) (f.positive p) ≤ 2^f.wt := by
  have he : eval (fun _ => 1) (f.positive p) = f.ev (fun i => if i<p then 1 else 0) := by
    induction f with
    | zero | one => simp [positive,ev]
    | slot i => by_cases h : i < p <;> simp [positive,ev,h]
    | add a b ha hb | mul a b ha hb => simp [positive,ev,ha,hb]
  rw [he]
  exact f.ev_bound le_rfl fun i => by split <;> norm_num

variable [Fintype Y]
def feature [CommSemiring K] (u : Y →₀ ℕ) (x : Y → K) := ∏ i, x i ^ u i

theorem expand (P : MvPolynomial Y ℂ) (x : Y → ℂ) :
    eval x P = ∑ u : P.support, P.coeff u.val * feature u.val x := by
  classical
  change eval₂ (RingHom.id ℂ) x P = _
  rw [eval₂_eq',← Finset.sum_attach]
  rfl

theorem coeff_le (P : MvPolynomial Y ℕ) (u : Y →₀ ℕ) :
    P.coeff u ≤ eval (fun _ => 1) P := by
  classical
  change _ ≤ eval₂ (RingHom.id ℕ) _ _
  rw [eval₂_eq']
  simp only [RingHom.id_apply,one_pow,Finset.prod_const_one,mul_one]
  by_cases h : u ∈ P.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) h
  · simp [notMem_support_iff.mp h]

def column (f : Y → Formula) (p : ℕ) (u : Y →₀ ℕ) :=
  feature u (fun i => (f i).positive p)

theorem column_bound {f : Y → Formula} (hf : ∀ i, (f i).wt ≤ M)
    (hc : Fintype.card Y ≤ M) {u : Y →₀ ℕ} (hu : ∀ i, u i ≤ D) (v : Fin p →₀ ℕ) :
    (column f p u).coeff v ≤ 2^(M*D*M) := by
  apply (coeff_le _ _).trans
  simp only [column,feature,map_prod,map_pow]
  calc
    _ ≤ ∏ _ : Y, (2^M)^D := Finset.prod_le_prod' fun i _ =>
      (Nat.pow_le_pow_left (((f i).ones p).trans
        (Nat.pow_le_pow_right (by decide) (hf i))) _).trans
          (Nat.pow_le_pow_right (by positivity) (hu i))
    _ ≤ _ := by
      rw [Finset.prod_const,Finset.card_univ,← pow_mul,← pow_mul,← mul_assoc]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hc)

theorem column_eval (f : Y → Formula) (u : Y →₀ ℕ) (c : Fin p → ℂ) :
    eval₂Hom (Nat.castRingHom ℂ) c (column f p u) =
    feature u (fun i => eval c ((f i).poly p)) := by
  simp only [column,feature,map_prod,map_pow,Formula.positive_eval]

theorem kernel_iff [Fintype I] (f : Y → Formula) (p : ℕ) (u : I → Y →₀ ℕ) (c : I → ℂ) :
    (∀ v, ∑ i, c i * ((column f p (u i)).coeff v : ℂ) = 0) ↔
    (∀ x : Fin p → ℂ, ∑ i, c i * feature (u i) (fun j => eval x ((f j).poly p)) = 0) := by
  let Q := ∑ i, C (c i) * MvPolynomial.map (Nat.castRingHom ℂ) (column f p (u i))
  have hc (v) : Q.coeff v = ∑ i, c i * ((column f p (u i)).coeff v : ℂ) := by
    simp [Q,coeff_sum,coeff_C_mul,coeff_map]
  have he (x : Fin p → ℂ) : eval x Q =
      ∑ i, c i * feature (u i) (fun j => eval x ((f j).poly p)) := by
    simp only [Q,map_sum,map_mul,eval_C,eval_map]
    exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (column_eval f (u i) x)
  constructor
  · intro h x
    have hz : Q = 0 := by ext v; rw [hc,h] <;> simp
    rw [← he,hz,map_zero]
  · intro h v
    have hz : Q = 0 := MvPolynomial.funext fun x => by rw [he,h,map_zero]
    rw [← hc,hz] <;> simp

def test (S : Finset (Y →₀ ℕ)) (c : S → ℤ) (x : Y → ℂ) :=
  ∑ i, (c i : ℂ) * feature i.val x

theorem integer_test (hz : Heintz) (hm : 1 ≤ M)
    (hc : Fintype.card Y ≤ M) {f : Y → Formula} (hf : ∀ i, (f i).wt ≤ M)
    (hD : M^M ≤ D) (hA : (D+1)^M ≤ A) (x : Y → ℂ)
    (hx : ¬ InZariskiClosure (Set.range fun c : Fin p → ℂ =>
      fun i => eval c ((f i).poly p)) x) :
    ∃ (S : Finset (Y →₀ ℕ)) (z : S → ℤ), Fintype.card S ≤ A ∧
      (∀ i : S, ∀ j, i.val j ≤ D) ∧ (∀ i, |z i| ≤ (↑(A*2^(M*D*M)) : ℤ)^A) ∧
      (∀ c : Fin p → ℂ, test S z (fun i => eval c ((f i).poly p)) = 0) ∧
      test S z x ≠ 0 := by
  classical
  obtain ⟨P,hP,hf0,hne⟩ := hz (Fin p) Y (fun i => (f i).poly p) M hm
    (fun i => ((f i).poly_degree p).trans (hf i)) x hx
  have hu (i : P.support) (j : Y) : i.val j ≤ D :=
    (monomial_le_degreeOf j i.property).trans ((degreeOf_le_totalDegree _ _).trans
      (hP.trans ((Nat.pow_le_pow_right hm hc).trans hD)))
  let code (i : P.support) (j : Y) : Fin (D+1) := ⟨i.val j, Nat.lt_succ_of_le (hu i j)⟩
  have hinj : Function.Injective code := fun i j h => Subtype.ext
    (Finsupp.ext fun k => congrArg Fin.val (congrFun h k))
  have hcard : Fintype.card P.support ≤ A := by
    apply (Fintype.card_le_of_injective _ hinj).trans
    rw [Fintype.card_fun,Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by omega) hc).trans hA
  have hker := (kernel_iff f p (fun i : P.support => i.val) (fun i => P.coeff i.val)).mpr
    (fun c => by rw [← expand,hf0])
  obtain ⟨r,b,w,hb,hk,hw⟩ := kernel_generators _ _ (fun v (i : P.support) => (column f p i.val).coeff v)
    A (2^(M*D*M)) ((show 0 < (D+1)^M by positivity).trans_le hA) (Nat.one_le_pow _ _ (by decide))
    hcard (fun v i => column_bound hf hc (hu i) v) _ hker
  have hx' : ∃ l, test P.support (b l) x ≠ 0 := by
    by_contra! h
    apply hne
    rw [expand]
    simp only [hw,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun l _ => by rw [← Finset.mul_sum]; exact mul_eq_zero_of_right _ (h l)
  obtain ⟨l,hl⟩ := hx'
  exact ⟨_,b l,hcard,hu,hb l,(kernel_iff f p (fun i : P.support => i.val)
    (fun j => (b l j : ℂ))).mp (hk l),hl⟩

end Hessian

end MatrixComplexity.AttentionPrecision
