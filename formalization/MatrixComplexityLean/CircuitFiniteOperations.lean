import MatrixComplexityLean.CircuitWork

/-! # Explicit costs for scalar formulas and finite families -/

noncomputable section

namespace MatrixComplexity.ArithmeticFormula.Formula

variable {I J : Type*}

def sumFin : (n : ℕ) → (Fin n → Formula I) → Formula I
  | 0, _ => .scalar 0
  | n+1, f => .binary .add (f 0) (sumFin n (fun i => f i.succ))

theorem sumFin_value (n : ℕ) (f : Fin n → Formula I) (x : I → ℝ) :
    (sumFin n f).value x = ∑ i, (f i).value x := by
  induction n with
  | zero => simp [sumFin, value]
  | succ n ih => simp [sumFin, value, Operation.value, Fin.sum_univ_succ, ih]

theorem sumFin_operations (n : ℕ) (f : Fin n → Formula I) :
    (sumFin n f).operations = n + ∑ i, (f i).operations := by
  induction n with
  | zero => simp [sumFin, operations]
  | succ n ih => simp only [sumFin, operations, ih, Fin.sum_univ_succ]; omega

def total [Fintype J] (f : J → Formula I) : Formula I :=
  sumFin (Fintype.card J) (f ∘ (Fintype.equivFin J).symm)

@[simp] theorem total_value [Fintype J] (f : J → Formula I) (x : I → ℝ) :
    (total f).value x = ∑ j, (f j).value x := by
  rw [total, sumFin_value]
  exact Equiv.sum_comp (Fintype.equivFin J).symm (fun j => (f j).value x)

theorem total_operations [Fintype J] (f : J → Formula I) :
    (total f).operations = Fintype.card J + ∑ j, (f j).operations := by
  rw [total, sumFin_operations]
  exact congrArg (Fintype.card J + ·) (Equiv.sum_comp (Fintype.equivFin J).symm (fun j => (f j).operations))

theorem total_bound [Fintype J] (f : J → Formula I) {s : ℕ} (h : ∀ j, (f j).operations ≤ s) :
    (total f).operations ≤ Fintype.card J * (1 + s) := by
  rw [total_operations, Nat.mul_add, Nat.mul_one]
  apply Nat.add_le_add_left
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)

def pow (p : Formula I) : ℕ → Formula I
  | 0 => .scalar 1
  | n+1 => .binary .mul (p.pow n) p

@[simp] theorem pow_value (p : Formula I) (n : ℕ) (x : I → ℝ) :
    (p.pow n).value x = (p.value x)^n := by
  induction n with
  | zero => simp [pow, value]
  | succ n ih => simp [pow, value, Operation.value, ih, pow_succ]

theorem pow_operations (p : Formula I) (n : ℕ) :
    (p.pow n).operations = n * (p.operations + 1) := by
  induction n with
  | zero => simp [pow, operations]
  | succ n ih => rw [pow, operations, ih, Nat.succ_mul, Nat.add_assoc]

end MatrixComplexity.ArithmeticFormula.Formula

namespace MatrixComplexity.CircuitWork

open ArithmeticFormula Set

variable {I J K : Type*}

theorem df_total [Fintype I] [Fintype J] [Fintype K] (port : J → K → I) :
    DF (fun (x : Data I) j => ∑ k, x (port j k)) (Fintype.card J * Fintype.card K) := by
  apply df_formula_bound (fun j => Formula.total (fun k => .read (port j k)))
  · simp [Formula.value]
  · simp [Formula.total_operations, Formula.operations]

theorem df_dot [Fintype I] [Fintype J] [Fintype K] (a b : J → K → I) :
    DF (fun (x : Data I) j => ∑ k, x (a j k) * x (b j k))
      (Fintype.card J * (Fintype.card K * 2)) := by
  apply df_formula_bound (fun j => Formula.total (fun k => .binary .mul (.read (a j k)) (.read (b j k))))
  · simp [Formula.value, Operation.value]
  · intro j
    exact Formula.total_bound _ (s := 1) (fun _ => le_rfl)

theorem df_op [Fintype I] [Fintype J] (op : Operation) (a b : J → I) :
    DF (fun (x : Data I) j => op.value (x (a j)) (x (b j))) (Fintype.card J) := by
  simpa using df_formula_bound (s := 1) (fun j => Formula.binary op (.read (a j)) (.read (b j)))
    (f := fun x j => op.value (x (a j)) (x (b j))) (fun _ _ => rfl) (fun _ => le_rfl)

theorem df_scale [Fintype I] [Fintype J] (w : J → ℝ) (ρ : J → I) :
    DF (fun (x : Data I) j => w j * x (ρ j)) (Fintype.card J) := by
  simpa using df_formula_bound (s := 1) (fun j => Formula.binary .mul (.scalar (w j)) (.read (ρ j)))
    (f := fun x j => w j * x (ρ j)) (fun _ _ => rfl) (fun _ => le_rfl)

theorem df_translate [Fintype I] (b : Data I) :
    DF (fun (x : Data I) j => x j - b j) (Fintype.card I) := by
  simpa using df_formula_bound (s := 1) (fun j => Formula.binary .sub (.read j) (.scalar (b j)))
    (f := fun x j => x j - b j) (fun _ _ => rfl) (fun _ => le_rfl)

end MatrixComplexity.CircuitWork
