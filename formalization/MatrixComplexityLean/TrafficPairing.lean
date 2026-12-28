import MatrixComplexityLean.TrafficSensitivity

/-! # Embedding a positive matrix in paired keys -/

noncomputable section
namespace MatrixComplexity.Communication

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms Functional
open ExactPolynomialAttention (Rows Inputs qPort kPort vPort score)
open scoped BigOperators Matrix Topology Classical

variable {X O I J Y Z K A B C : Type} {n m d h k l r s t a b M T p u v w : ℕ} {α μ ε η δ : ℝ}

open AttentionPrecision (att mean value)
open ExactPolynomialAttention.JetCircuit (line line_zero)
variable [NeZero n]

structure Pairing (n r s d : ℕ) where
  key : Fin r × Bool ↪ Fin n
  slot : Fin r ⊕ Fin s ↪ Fin d

variable (e : Pairing n r s d)

def shiftEntry (b : Bool) (z : ℝ) := 1+z*z+(if b then z else 0)
theorem shift_positive (b : Bool) (z : ℝ) : 0 < shiftEntry b z := by
  cases b <;> simp [shiftEntry] <;> nlinarith [sq_nonneg (z+1/2)]

def posL (b : Bool) (x : Data (Raw n r s)) (i : Fin n) (j : Fin r) :=
  shiftEntry b (x (.inl (i,j)))
def keyMatrix (x : Data (Raw n r s)) (j : Fin r) (k : Fin s) := x (.inr (j,k))
def projected (b : Bool) (x : Data (Raw n r s)) (i : Fin n) (k : Fin s) :=
  ∑ j, posL b x i j * keyMatrix x j k

def queryInput (P : Fin n → Fin r → ℝ) (i : Fin n) :=
  fill e.slot (Sum.elim (fun j => Real.log (P i j)) 0)
def keyInput (R : Fin r → Fin s → ℝ) (p : Fin r × Bool) :=
  fill e.slot (Sum.elim (spike p.1) (fun k => sign p.2 * R p.1 k))

def arrange (P : Fin n → Fin r → ℝ) (R : Fin r → Fin s → ℝ) : Data (Inputs n d) :=
  Sum.elim (Sum.elim (fun i => queryInput e P i.1 i.2)
    (fun j => fill e.key (fun p => keyInput e R p j.2) j.1)) (fill e.key (fun p => sign p.2))

def arrangeAt (b : Bool) (x : Data (Raw n r s)) := arrange e (posL b x) (keyMatrix x)
def chosen (i : Fin n) (k : Fin s) := qPort i (e.slot (.inr k))

theorem paired_score (P : Fin n → Fin r → ℝ) (R : Fin r → Fin s → ℝ)
    (i : Fin n) (p : Fin r × Bool) :
    score (arrange e P R) i (e.key p) = Real.log (P i p.1) := by
  let f := fun u => queryInput e P i u * keyInput e R p u
  have hs : score (arrange e P R) i (e.key p) = ∑ u, f u := by
    simp [f,score,arrange,qPort,kPort]
  have ht : (∑ u, f (e.slot u)) = ∑ u, f u := by
    apply Fintype.sum_of_injective _ e.slot.injective
    · intro j hj;simp [f,queryInput,fill_off _ _ hj]
    · intro u;rfl
  rw [hs,← ht,Fintype.sum_sum_type]
  simp [f,queryInput,keyInput,spike,mul_ite]

theorem paired_off (P : Fin n → Fin r → ℝ) (R : Fin r → Fin s → ℝ) (i : Fin n)
    {j : Fin n} (h : j ∉ range e.key) :
    score (arrange e P R) i j = 0 ∧ arrange e P R (vPort j) = 0 := by
  simp [score,arrange,kPort,vPort,fill_off _ _ h]

theorem paired_sum (f : Fin n → ℝ) (c : ℝ) (h : ∀ j ∉ range e.key, f j = c) :
    ∑ j, f j = (∑ j, ((f (e.key (j,true))-c)+(f (e.key (j,false))-c))) + n*c := by
  have he : (∑ j, (f (e.key j) - c)) = ∑ j, (f j - c) := by
    apply Fintype.sum_of_injective _ e.key.injective
    · intro j hj;rw [h j hj,sub_self]
    · intro j;rfl
  rw [Fintype.sum_prod_type] at he
  simp only [Fintype.sum_bool] at he
  rw [he,Finset.sum_sub_distrib]
  simp

variable {P : Fin n → Fin r → ℝ} {R : Fin r → Fin s → ℝ}

theorem paired_zero (P : Fin n → Fin r → ℝ) (R : Fin r → Fin s → ℝ) (i : Fin n) :
    num (arrange e P R) i = 0 := by
  rw [num,paired_sum e _ 0 (fun j hj => by rw [(paired_off e P R i hj).2,mul_zero])]
  simp only [paired_score]
  simp only [arrange,vPort,Sum.elim_inr,fill_hit]
  simp [sign]

theorem paired_num (hp : ∀ i j, 0 < P i j) (R : Fin r → Fin s → ℝ) (i : Fin n)
    (k : Fin s) : sensitivity (arrange e P R) i (e.slot (.inr k)) =
      2 * (∑ j, P i j * R j k) := by
  rw [sensitivity,paired_sum e _ 0 (fun j hj => by rw [(paired_off e P R i hj).2,mul_zero])]
  simp only [paired_score,Real.exp_log (hp _ _)]
  simp [arrange,keyInput,vPort,kPort,sign,Finset.sum_add_distrib]
  <;> ring

theorem paired_den (hp : ∀ i j, 0 < P i j) (R : Fin r → Fin s → ℝ) (i : Fin n) :
    den (arrange e P R) i = 2*(∑ j, P i j) + n - 2*r := by
  rw [den,paired_sum e _ 1 (fun j hj => by rw [(paired_off e P R i hj).1,Real.exp_zero])]
  simp [paired_score,Real.exp_log (hp _ _),Finset.sum_add_distrib,Finset.sum_sub_distrib]
  <;> ring

theorem paired_gradient (hp : ∀ i j, 0 < P i j) (R : Fin r → Fin s → ℝ)
    (i : Fin n) (k : Fin s) (M : ℕ) :
    (2*(∑ j, P i j) + n - 2*r)/2 * partials (attention n d M) (arrange e P R) (chosen e i k) =
      ∑ j, P i j * R j k := by
  have he := (total_partial (arrange e P R) i (e.slot (.inr k)) M (paired_zero e P R)).deriv
  have h0 : den (arrange e P R) i ≠ 0 := (positive _ _).ne'
  rw [partials,chosen,he,paired_num e hp,← paired_den e hp R]
  field_simp

end MatrixComplexity.Communication
