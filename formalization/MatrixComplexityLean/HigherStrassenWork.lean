import MatrixComplexityLean.HigherKernelPad

/-! # Two square kernel products and the normalized Strassen circuit -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open ArithmeticFormula

def squared (n : ℕ) := rectWork n n n

def normalWork (n : ℕ) := n*n + 2*squared n + 5*(n*n)
def strassenWork (n d : ℕ) := edgeWork n d + normalWork n + n

def edgeA (x : Data (Full n)) : Mat n n := Matrix.of fun i j => x (.inl (.inl (i,j)))
def edgeB (x : Data (Full n)) : Mat n n := Matrix.of fun j k => x (.inl (.inr (.inl (j,k))))
def edgeC (x : Data (Full n)) : Mat n n := Matrix.of fun k i => x (.inl (.inr (.inr (k,i))))
def weighted (x : Data (Full n)) := valueWeightedA (edgeA x) (fun j => x (.inr (.inl j)))

def sums (x : Data (Full n)) : Data (Fin n ⊕ Fin n) :=
  Sum.elim (fun i => ∑ k, (weighted x * edgeB x) i k * x (.inr (.inr k)) * edgeC x k i)
    (fun i => ∑ k, (edgeA x * edgeB x) i k * edgeC x k i)

theorem sum_work (n : ℕ) : DF (sums (n:=n)) (normalWork n) := by
  let a := fun p : Pair n => (Sum.inl (.inl p) : Full n)
  let b := fun p : Pair n => (Sum.inl (.inr (.inl p)) : Full n)
  have hm := (rectWork_spec n n n).get (I:=Fin n) (J:=Fin n) (K:=Fin n)
    (by simp) (by simp) (by simp)
  have hu := (read true univ (Sum.elim a b)).thenDo hm
  have hw := (df_op .mul a (fun p => .inr (.inl p.2))).keepInputs
  have hp := (hw.view (Sum.elim Sum.inr (Sum.inl ∘ b))).thenDo hm
  let ports := Full n ⊕ Pair n ⊕ Pair n
  let F (i k : Fin n) : Formula ports :=
    .binary .mul (.binary .mul (.read (.inr (.inl (i,k)))) (.read (.inl (.inr (.inr k)))))
      (.read (.inl (.inl (.inr (.inr (k,i))))))
  have hf := df_formula_bound (f:=fun x i => (Formula.total (F i)).value x) (fun i => Formula.total (F i)) (fun _ _ => rfl)
    (s:=Fintype.card (Fin n)*(1+2)) (fun i => Formula.total_bound (F i) (fun _ => le_rfl))
  have hg := df_dot (fun (i k : Fin n) => (Sum.inr (.inr (i,k)) : ports))
    (fun i k => .inl (.inl (.inr (.inr (k,i)))))
  have h := (hp.pair hu).keepInputs.thenDo (hf.pair hg)
  simp only [Fintype.card_prod,Fintype.card_fin,zero_add] at h
  apply (h.congr (f':=sums) ?_).mono
  · unfold normalWork squared; ring_nf; exact le_rfl
  · rintro x (i|i)
    · simp only [Formula.total_value,Formula.value,F,Operation.value,Sum.elim_inl,Sum.elim_inr]; rfl
    · rfl

theorem sum_nonzero (x : Data (Input (m+1) d)) (i : Fin (m+1)) :
    sums (expanded x) (.inr i) ≠ 0 := by
  have h := (strassenDen_pos (Q x) (K₁ x) (K₂ x) i).ne'
  rw [strassenDen,Finset.sum_comm] at h
  simp only [sums,Sum.elim_inr,Matrix.mul_apply,Finset.sum_mul]
  exact h

theorem strassen_circuit (n d : ℕ) [NeZero n] :
    Budget univ (attention (n:=n) (d:=d) .strassen) (strassenWork n d) (need .strassen n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    have h := (expanded_work m d).thenDF (sum_work (m+1))
    let V := {y : Data (Fin (m+1) ⊕ Fin (m+1)) | ∀ i, y (.inr i) ≠ 0}
    have hh := h.compOn (Budget.divide (U:=V) Sum.inl Sum.inr (fun _ h => h))
      (fun x _ i => sum_nonzero x i)
    rw [Fintype.card_fin] at hh
    apply hh.congr
    intro x i
    exact (strassenAttention_twoProducts (Q x) (K₁ x) (K₂ x) (values x) (weights x) i).symm

end MatrixComplexity.TensorAttention
