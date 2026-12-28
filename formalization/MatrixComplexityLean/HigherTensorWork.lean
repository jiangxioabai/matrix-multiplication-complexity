import MatrixComplexityLean.HigherCounts
import MatrixComplexityLean.RidgeInvert

/-! # One exponential per distinct nonreference tensor score and a cubic readout -/

noncomputable section
namespace MatrixComplexity.TensorAttention

open Set Filter Functional CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms
open scoped BigOperators Matrix Topology

variable {X I J K L : Type} [Field K] [Algebra ℝ K]
  {n d m s a : ℕ}


open ArithmeticFormula

def cp (x : Data (Tables n d)) (p : Triple n) :=
  ∑ u : Fin d, x (.inl (p.1,u)) * x (.inr (.inl (p.2.1,u))) * x (.inr (.inr (p.2.2,u)))

theorem naive_cp (n d : ℕ) : DF (cp (n:=n) (d:=d)) (n^3*(3*d)) := by
  let F (p : Triple n) (u : Fin d) : Formula (Tables n d) :=
    .binary .mul (.binary .mul (.read (.inl (p.1,u))) (.read (.inr (.inl (p.2.1,u)))))
      (.read (.inr (.inr (p.2.2,u))))
  have h : DF (cp (n:=n) (d:=d)) (Fintype.card (Triple n)*(Fintype.card (Fin d)*(1+2))) :=
    df_formula_bound (fun i => Formula.total (F i))
      (by intro x i; rw [Formula.total_value]; rfl) (fun i => Formula.total_bound (F i) (fun _ => le_rfl))
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  convert h using 1
  ring

variable [NeZero n]

def shifted (x : Data (Input n d)) (p : Triple n) := Real.exp (delta .tensor p.1 p.2 x)

def restore (z : Data (TensorIndices n)) (p : Triple n) :=
  if h : p.2 ≠ (0,0) then z (p.1,⟨p.2,h⟩) else 1

theorem shifted_work (hdf : DF (cp (n:=n) (d:=d)) s) :
    Budget univ (shifted (n:=n) (d:=d)) (s+2*(n^3-n)) (n^3-n) := by
  have hf := (read true univ (Sum.inl : Tables n d → Input n d)).thenDo hdf
  have hg := hf.thenDo (df_op .sub (fun p : TensorIndices n => (p.1,p.2.val)) (fun p => (p.1,0,0)))
  have hd : DF (restore (n:=n)) 0 := RidgePrediction.hardwire _ (by
    intro p
    by_cases h : p.2 ≠ (0,0)
    · exact Or.inr ⟨(p.1,⟨p.2,h⟩),fun _ => dif_pos h⟩
    · exact Or.inl ⟨1,fun _ => dif_neg h⟩)
  have hh := ((Budget.of_df hg univ).thenDo (Budget.exps univ (id : TensorIndices n → _))).thenDF hd
  rw [tensor_card,zero_add,zero_add,add_zero,add_assoc,← two_mul] at hh
  apply hh.congr
  rintro x ⟨i,p⟩
  by_cases hp : p ≠ (0,0)
  · simp only [restore,dif_pos hp]; rfl
  · obtain rfl := not_not.mp hp
    simp [shifted,delta,restore]

def joint (x : Data (Input n d)) : Data (Fin n ⊕ Fin n) :=
  Sum.elim (fun i => ∑ p : Pair n, shifted x (i,p) * values x p.1 * weights x p.2)
    (fun i => ∑ p : Pair n, shifted x (i,p))

theorem joint_work (h : DF (cp (n:=n) (d:=d)) s) :
    Budget univ (joint (n:=n) (d:=d)) (s+6*n^3) (n^3-n) := by
  let B := Input n d ⊕ Triple n
  let F (i : Fin n) (p : Pair n) : Formula B := .binary .mul
    (.binary .mul (.read (.inr (i,p))) (.read (.inl (.inr (.inl p.1)))))
    (.read (.inl (.inr (.inr p.2))))
  have hf := df_formula_bound (f:=fun x i => (Formula.total (F i)).value x)
    (fun i => Formula.total (F i)) (fun _ _ => rfl) (s:=Fintype.card (Pair n)*(1+2))
    (fun i => Formula.total_bound (F i) (fun _ => le_rfl))
  have hg := df_total (fun (i : Fin n) (p : Pair n) => (Sum.inr (i,p) : B))
  have ht := (shifted_work h).keepInputs.thenDF (hf.pair hg)
  simp only [Fintype.card_prod,Fintype.card_fin] at ht
  apply (ht.congr (g:=joint) ?_).mono _ le_rfl
  · rintro x (i|i)
    · simp only [Sum.elim_inl,Formula.total_value]; rfl
    · rfl
  · nlinarith [Nat.sub_le (n^3) n]

theorem tensor_circuit (h : DF (cp (n:=n) (d:=d)) s) :
    Budget univ (attention (n:=n) (d:=d) .tensor) (s+6*n^3+n) (n^3-n) := by
  let V := {y : Data (Fin n ⊕ Fin n) | ∀ i, y (.inr i) ≠ 0}
  have hh := (joint_work h).compOn (Budget.divide (U:=V) Sum.inl Sum.inr (fun _ h => h))
    (fun x _ i => (show 0 < ∑ p : Pair n, shifted x (i,p) from
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne')
  rw [Fintype.card_fin] at hh
  apply hh.congr
  intro x i
  rw [attention,normalizedPairAttention_relative _ 0 0,normalizedPairAttention_eq_ratio]
  simp only [joint,Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type]
  rfl

end MatrixComplexity.TensorAttention
