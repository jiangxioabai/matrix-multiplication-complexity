import MatrixComplexityLean.ClippingWeights
import MatrixComplexityLean.CircuitMatrixProducts

/-!
# Shape-adaptive clipping algorithms as legal real computation trees

For each example take either the actual gradient or the two small Gram
matrices. Given the weights, a single stacked product always suffices for
the full answer. The entry-only algorithm avoids that last product.
-/

noncomputable section

namespace MatrixComplexity.PerExampleGradientClipping

open CircuitWork Set
open scoped Matrix

variable {m T d s : ℕ}

def norms (m T d : ℕ) (z : Data (Input m T d)) (e : Fin m) := frobeniusSq (grad z e)
def weights (m T d : ℕ) (z : Data (Input m T d)) (e : Fin m) := clippingScale (norms m T d z e)

theorem df_plain (m T d : ℕ) : DF (plain m T d) (cyclicWork d (m*T)) := by
  let p : ProductIn (Fin d) (Fin m × Fin T) (Fin d) → Input m T d := Sum.elim
    (fun q => .inl (q.2.1,q.2.2,q.1)) (fun q => .inr (q.1.1,q.1.2,q.2))
  have h := (read true univ p).thenDo ((cyclicWork_spec d (m*T)).1.get
    (K := Fin d) (by simp) (by simp) (by simp))
  rw [zero_add] at h
  exact h

theorem df_tall_norms (m T d : ℕ) :
    DF (norms m T d) (m*cyclicWork d T + m*((d*d)*2)) := by
  have h (e : Fin m) : DF (fun (z : Data (Input m T d)) (p : Output d) =>
      grad z e p.1 p.2) (cyclicWork d T) := by
    let p : ProductIn (Fin d) (Fin T) (Fin d) → Input m T d := Sum.elim
      (fun a => .inl (e,a.2,a.1)) (fun b => .inr (e,b.1,b.2))
    have h := (read true univ p).thenDo ((cyclicWork_spec d T).1.get
      (K := Fin d) (by simp) (by simp) (by simp))
    rw [zero_add] at h
    exact h
  have h' := (df_parallel _ h).thenDo
    (df_dot (fun e p => (e,p)) (fun e p => (e,p)))
  simp only [Output,Fintype.card_prod,Fintype.card_fin] at h'
  apply h'.congr
  intro z e
  simp only [norms,frobeniusSq,Fintype.sum_prod_type,pow_two]

theorem df_wide_norms (m T d : ℕ) :
    DF (norms m T d) (m*cyclicWork T d + m*cyclicWork T d + m*((T*T)*2)) := by
  let R := Fin m × Fin T × Fin d
  have h (ρ : R → Input m T d) (e : Fin m) :
      DF (fun (z : Data (Input m T d)) (p : Output T) =>
        ∑ j, z (ρ (e,p.1,j)) * z (ρ (e,p.2,j))) (cyclicWork T d) := by
    let p : ProductIn (Fin T) (Fin d) (Fin T) → Input m T d := Sum.elim
      (fun a => ρ (e,a.1,a.2)) (fun b => ρ (e,b.2,b.1))
    have h := (read true univ p).thenDo ((cyclicWork_spec T d).1.get
      (K := Fin T) (by simp) (by simp) (by simp))
    rw [zero_add] at h
    exact h
  have h' := ((df_parallel _ (h Sum.inl)).pair (df_parallel _ (h Sum.inr))).thenDo
    (df_dot (fun e p => Sum.inl (e,p)) (fun e p => Sum.inr (e,p)))
  simp only [Output,Fintype.card_prod,Fintype.card_fin] at h'
  apply h'.congr
  intro z e
  rw [norms,grad,frobeniusSq_transpose_mul,frobeniusPair,Fintype.sum_prod_type]
  rfl

def plainBudget (m T d : ℕ) := cyclicWork d (m*T)
def weightBudget (m T d : ℕ) :=
  2*(m*cyclicWork (min T d) (max T d)) + m*((min T d*min T d)*2) + 3*m
def entryBudget (m T d : ℕ) := weightBudget m T d + m*(T*2) + m*2
def fullBudget (m T d : ℕ) := weightBudget m T d + m*(T*d) + plainBudget m T d

theorem build_weights (m T d : ℕ) : Block (weights m T d) (weightBudget m T d) := by
  unfold weightBudget
  have h : DF (norms m T d)
      (2*(m*cyclicWork (min T d) (max T d)) + m*((min T d*min T d)*2)) := by
    rcases le_total d T with h|h
    · rw [min_eq_right h,max_eq_left h]
      exact (df_tall_norms m T d).mono (by omega)
    · rw [min_eq_left h,max_eq_right h,two_mul]
      exact df_wide_norms m T d
  exact (Block.df h).thenDo Block.weights

theorem build_entry (m T d : ℕ) [NeZero d] : Solves univ (first m T d) (entryBudget m T d) := by
  have h := df_dot (fun (e : Fin m) (t : Fin T) => (Sum.inl (e,t,0) : Input m T d))
    (fun e t => Sum.inr (e,t,0))
  have h' := df_dot (fun (_ : Unit) (e : Fin m) => (Sum.inl e : Fin m ⊕ Fin m))
    (fun _ e => Sum.inr e)
  rw [Fintype.card_fin,Fintype.card_fin] at h
  simp only [Fintype.card_fin,Fintype.card_unit,one_mul] at h'
  apply (((build_weights m T d).pair (Block.df h)).thenDo (Block.df h')).solves.congr
  intro z _ _
  simp only [first,full,Matrix.sum_apply,clippedMatrix,Matrix.smul_apply,smul_eq_mul,
    Sum.elim_inl,Sum.elim_inr]
  rfl

theorem build_full (m T d : ℕ) : Solves univ (full m T d) (fullBudget m T d) := by
  let R := Input m T d ⊕ Fin m
  let W := Fin m × Fin T × Fin d
  have h := df_op .mul (fun p : W => (Sum.inr p.1 : R)) (fun p => Sum.inl (Sum.inr p))
  simp only [W,Fintype.card_prod,Fintype.card_fin] at h
  let p : Input m T d → R ⊕ W := Sum.elim (fun q => .inl (.inl (.inl q))) Sum.inr
  have hw := (build_weights m T d).keep.thenDo (Block.df h).keep
  apply ((hw.view p).thenDo (Block.df (df_plain m T d))).solves.congr
  intro z _ q
  symm
  rw [full]
  unfold grad
  rw [clippedBatch_eq_scaled_stacked]
  simp only [plain,Matrix.mul_apply,stackedExamples,Matrix.transpose_apply,aggregateFeatures,
    aggregateBackprop,p,Sum.elim_inl,Sum.elim_inr,weights,norms,grad,frobeniusSq_transpose_mul,
    Matrix.smul_apply,smul_eq_mul,ArithmeticFormula.Operation.value]

/-- Each infimum is attained, including at dimensions equal to one. -/
theorem optimal (m T d : ℕ) [NeZero d] :
    Solves univ (plain m T d) (treeCost (plain m T d)) ∧
    Solves univ (first m T d) (treeCost (first m T d)) ∧
    Solves univ (full m T d) (treeCost (full m T d)) :=
  ⟨(Block.df (df_plain m T d)).solves.attained,(build_entry m T d).attained,
    (build_full m T d).attained⟩

theorem algorithm_bounds (m T d : ℕ) [NeZero d] :
    treeCost (plain m T d) ≤ plainBudget m T d ∧
    treeCost (first m T d) ≤ entryBudget m T d ∧
    treeCost (full m T d) ≤ fullBudget m T d :=
  ⟨treeCost_le (Block.df (df_plain m T d)).solves,treeCost_le (build_entry m T d),
    treeCost_le (build_full m T d)⟩

end MatrixComplexity.PerExampleGradientClipping
