import MatrixComplexityLean.CircuitLowerBounds
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# A matrix product verifier with one comparison

The verifier evaluates the multiplication circuit once. It appends one
subtraction, one multiplication, and one addition per output coordinate.
The last register is compared with zero.
-/

namespace MatrixComplexity.MatrixProductVerification

open ArithmeticCircuits BilinearAlgorithms

section Compilation

variable {ι κ τ : Type*}

private def claimGate {n : ℕ} : Gate ℝ ι κ n → Gate ℝ ι (κ ⊕ τ) n
  | .constant a => .constant a
  | .left i => .left i
  | .right j => .right (Sum.inl j)
  | .add i j => .add i j
  | .sub i j => .sub i j
  | .mul i j => .mul i j

private def withClaim {n : ℕ} : Program ℝ ι κ n → Program ℝ ι (κ ⊕ τ) n
  | .empty => .empty
  | .push P g => .push (withClaim P) (claimGate g)

private def evalClaim {n : ℕ} (P : Program ℝ ι (κ ⊕ τ) n)
    (x : ι → ℝ) (y : κ → ℝ) (z : τ → ℝ) :=
  P.eval (RingHom.id ℝ) x (Sum.elim y z)

@[simp] private theorem evalClaim_push_zero {n : ℕ} (P : Program ℝ ι (κ ⊕ τ) n)
    (g : Gate ℝ ι (κ ⊕ τ) n) (x : ι → ℝ) (y : κ → ℝ) (z : τ → ℝ) :
    evalClaim (P.push g) x y z 0 =
      g.runWith id x (Sum.elim y z) (· + ·) (· - ·) (· * ·) (evalClaim P x y z) := by
  simp [evalClaim, Program.eval, Program.runWith]

@[simp] private theorem evalClaim_push_succ {n : ℕ} (P : Program ℝ ι (κ ⊕ τ) n)
    (g : Gate ℝ ι (κ ⊕ τ) n) (x : ι → ℝ) (y : κ → ℝ) (z : τ → ℝ) (i : Fin n) :
    evalClaim (P.push g) x y z i.succ = evalClaim P x y z i := by
  simp [evalClaim, Program.eval, Program.runWith]

private theorem eval_withClaim {n : ℕ} (P : Program ℝ ι κ n)
    (x : ι → ℝ) (y : κ → ℝ) (z : τ → ℝ) (i : Fin n) :
    evalClaim (withClaim P) x y z i = P.eval (RingHom.id ℝ) x y i := by
  induction P with
  | empty => exact Fin.elim0 i
  | push P g ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [withClaim, evalClaim_push_zero]
      simp only [Program.eval, Program.runWith, Fin.cons_zero]
      cases g <;> simp [claimGate, Gate.runWith, ih, Program.eval]
    · simpa only [withClaim, evalClaim_push_succ, Program.eval, Program.runWith, Fin.cons_succ]
        using ih j

@[simp] private theorem cost_withClaim {n : ℕ} (P : Program ℝ ι κ n) :
    (withClaim (τ := τ) P).arithmeticCost = P.arithmeticCost := by
  induction P with
  | empty => rfl
  | push P g ih =>
    cases g <;> simp [withClaim, claimGate, Program.arithmeticCost, Gate.arithmeticCost, ih]

private structure CheckState (ι κ τ : Type*) (n : ℕ) where
  width : ℕ
  program : Program ℝ ι (κ ⊕ τ) width
  original : Fin n → Fin width
  total : Fin width

private def initialState {n : ℕ} (P : Program ℝ ι κ n) : CheckState ι κ τ n :=
  ⟨n + 1, (withClaim P).push (.constant 0), Fin.succ, 0⟩

private def addError {n : ℕ} (s : CheckState ι κ τ n) (entry : τ) (wire : Fin n) :
    CheckState ι κ τ n :=
  let load := s.program.push (.right (Sum.inr entry))
  let diff := load.push (.sub (s.original wire).succ 0)
  let square := diff.push (.mul 0 0)
  ⟨s.width + 4, square.push (.add 0 s.total.succ.succ.succ),
    fun i => (s.original i).succ.succ.succ.succ, 0⟩

private def compile {n : ℕ} (P : Program ℝ ι κ n) (out : τ → Fin n) :
    List τ → CheckState ι κ τ n
  | [] => initialState P
  | entry :: entries => addError (compile P out entries) entry (out entry)

private theorem compile_original {n : ℕ} (P : Program ℝ ι κ n) (out : τ → Fin n)
    (entries : List τ) (x : ι → ℝ) (y : κ → ℝ) (z : τ → ℝ) (i : Fin n) :
    let s := compile P out entries
    evalClaim s.program x y z (s.original i) = P.eval (RingHom.id ℝ) x y i := by
  induction entries with
  | nil => simp [compile, initialState, eval_withClaim]
  | cons entry entries ih =>
    simpa only [compile, addError, evalClaim_push_succ] using ih

private theorem compile_total {n : ℕ} (P : Program ℝ ι κ n) (out : τ → Fin n)
    (entries : List τ) (x : ι → ℝ) (y : κ → ℝ) (z : τ → ℝ) :
    let s := compile P out entries
    evalClaim s.program x y z s.total =
      (entries.map fun e => (P.eval (RingHom.id ℝ) x y (out e) - z e) ^ 2).sum := by
  induction entries with
  | nil => simp [compile, initialState, Gate.runWith]
  | cons entry entries ih =>
    have hw := compile_original P out entries x y z (out entry)
    dsimp only at ih hw ⊢
    simp only [compile, addError, evalClaim_push_zero, evalClaim_push_succ, Gate.runWith,
      Sum.elim_inr, List.map_cons, List.sum_cons, hw, ih, pow_two]

private theorem compile_cost {n : ℕ} (P : Program ℝ ι κ n) (out : τ → Fin n)
    (entries : List τ) :
    (compile P out entries).program.arithmeticCost = P.arithmeticCost + 3 * entries.length := by
  induction entries with
  | nil => simp [compile, initialState, Program.arithmeticCost, Gate.arithmeticCost]
  | cons entry entries ih =>
    simp only [compile, addError, Program.arithmeticCost, Gate.arithmeticCost, ih, List.length_cons]
    omega

private theorem list_squares_nonnegative (entries : List τ) (e : τ → ℝ) :
    0 ≤ (entries.map fun i => e i ^ 2).sum := by
  induction entries with
  | nil => simp
  | cons i entries ih =>
    simpa only [List.map_cons, List.sum_cons] using add_nonneg (sq_nonneg (e i)) ih

private theorem list_squares_eq_zero_iff (entries : List τ) (e : τ → ℝ) :
    (entries.map fun i => e i ^ 2).sum = 0 ↔ ∀ i ∈ entries, e i = 0 := by
  induction entries with
  | nil => simp
  | cons i entries ih =>
    rw [List.map_cons, List.sum_cons,
      add_eq_zero_iff_of_nonneg (sq_nonneg (e i)) (list_squares_nonnegative entries e),
      sq_eq_zero_iff, ih]
    exact ⟨fun h j hj => (List.mem_cons.mp hj).elim (fun he => by subst j; exact h.1) (h.2 j),
      fun h => ⟨h i (by simp), fun j hj => h j (List.mem_cons_of_mem _ hj)⟩⟩

end Compilation

/-- An exact multiplication program yields an exact verifier using a single
comparison to zero and three extra arithmetic gates per output coordinate.
Input and constant loads are free in both cost counts. -/
theorem exists_single_comparison_verifier {m k p n : ℕ}
    (P : MatrixProgram ℝ m k p n) (out : Fin m → Fin p → Fin n)
    (hcorrect : ∀ (A : Mat m k ℝ) (B : Mat k p ℝ) i j,
      P.eval (RingHom.id ℝ) (fun a => A a.1 a.2) (fun b => B b.1 b.2) (out i j) =
        (A * B) i j) :
    ∃ w : ℕ, ∃ Q : Program ℝ (Fin m × Fin k) ((Fin k × Fin p) ⊕ (Fin m × Fin p)) w,
      ∃ test : Fin w, Q.arithmeticCost = P.arithmeticCost + 3 * (m * p) ∧
      ∀ (A : Mat m k ℝ) (B : Mat k p ℝ) (C : Mat m p ℝ),
        (Q.eval (RingHom.id ℝ) (fun a => A a.1 a.2)
          (Sum.elim (fun b => B b.1 b.2) (fun c => C c.1 c.2)) test = 0 ↔ A * B = C) := by
  classical
  let entries := (Finset.univ : Finset (Fin m × Fin p)).toList
  let wire := fun ij : Fin m × Fin p => out ij.1 ij.2
  let s := compile P wire entries
  refine ⟨s.width, s.program, s.total, ?_, ?_⟩
  · simpa [s, entries, Fintype.card_prod] using compile_cost P wire entries
  · intro A B C
    change evalClaim s.program (fun a => A a.1 a.2) (fun b => B b.1 b.2)
      (fun c => C c.1 c.2) s.total = 0 ↔ A * B = C
    have h := compile_total P wire entries (fun a => A a.1 a.2)
      (fun b => B b.1 b.2) (fun c => C c.1 c.2)
    dsimp only at h
    change evalClaim (compile P wire entries).program _ _ _ (compile P wire entries).total = 0 ↔ _
    rw [h, list_squares_eq_zero_iff]
    simp only [wire, hcorrect, sub_eq_zero]
    constructor
    · intro h_entries
      ext i j
      exact h_entries (i, j) (by simp [entries])
    · intro he e _
      rw [he]

private theorem continuous_register_along {ι κ : Type*} {n : ℕ} (P : Program ℝ ι κ n)
    (x : ℝ → ι → ℝ) (y : ℝ → κ → ℝ)
    (hx : ∀ i, Continuous (fun t => x t i)) (hy : ∀ j, Continuous (fun t => y t j))
    (i : Fin n) : Continuous (fun t => P.eval (RingHom.id ℝ) (x t) (y t) i) := by
  induction P with
  | empty => exact Fin.elim0 i
  | push P g ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Program.eval, Program.runWith, Fin.cons_zero]
      cases g with
      | constant a => exact continuous_const
      | left j => exact hx j
      | right j => exact hy j
      | add a b => exact (ih a).add (ih b)
      | sub a b => exact (ih a).sub (ih b)
      | mul a b => exact (ih a).mul (ih b)
    · simpa only [Program.eval, Program.runWith, Fin.cons_succ] using ih j

/-- Any exact real Boolean verifier must be discontinuous along a line in
the claim space through one correct claim. -/
theorem no_continuous_boolean_verifier {m k p : ℕ}
    (result : Mat m k ℝ → Mat k p ℝ → Mat m p ℝ → ℝ) (D : Mat m p ℝ) (hD : D ≠ 0)
    (hcont : Continuous (fun t : ℝ => result 0 0 (t • D)))
    (haccept : ∀ (A : Mat m k ℝ) (B : Mat k p ℝ) (C : Mat m p ℝ), A * B = C →
      result A B C = 1)
    (hreject : ∀ (A : Mat m k ℝ) (B : Mat k p ℝ) (C : Mat m p ℝ), A * B ≠ C →
      result A B C = 0) : False := by
  let f : ℝ → ℝ := fun t => result 0 0 (t • D)
  change Continuous f at hcont
  have h0 : f 0 = 1 := by
    exact haccept 0 0 (0 • D) (by simp)
  have h1 : f 1 = 0 := by
    exact hreject 0 0 (1 • D) (by simpa using Ne.symm hD)
  have hmid : (1 / 2 : ℝ) ∈ Set.Icc (f 1) (f 0) := by
    rw [h0, h1]
    norm_num
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn hmid
  by_cases ht_correct : (0 : Mat m k ℝ) * (0 : Mat k p ℝ) = t • D
  · have h : f t = 1 := haccept 0 0 (t • D) ht_correct
    rw [h] at ht
    norm_num at ht
  · have h : f t = 0 := hreject 0 0 (t • D) ht_correct
    rw [h] at ht
    norm_num at ht

/-- A division-free arithmetic program has continuous outputs. In the
nontrivial claim space it needs a comparison for exact Boolean verification. -/
theorem no_comparison_free_verifier {m k p n : ℕ}
    (Q : Program ℝ (Fin m × Fin k) ((Fin k × Fin p) ⊕ (Fin m × Fin p)) n)
    (result : Fin n) (D : Mat m p ℝ) (hD : D ≠ 0)
    (haccept : ∀ (A : Mat m k ℝ) (B : Mat k p ℝ) (C : Mat m p ℝ), A * B = C →
      Q.eval (RingHom.id ℝ) (fun a => A a.1 a.2)
        (Sum.elim (fun b => B b.1 b.2) (fun c => C c.1 c.2)) result = 1)
    (hreject : ∀ (A : Mat m k ℝ) (B : Mat k p ℝ) (C : Mat m p ℝ), A * B ≠ C →
      Q.eval (RingHom.id ℝ) (fun a => A a.1 a.2)
        (Sum.elim (fun b => B b.1 b.2) (fun c => C c.1 c.2)) result = 0) : False := by
  let f (A : Mat m k ℝ) (B : Mat k p ℝ) (C : Mat m p ℝ) :=
    Q.eval (RingHom.id ℝ) (fun a => A a.1 a.2)
      (Sum.elim (fun b => B b.1 b.2) (fun c => C c.1 c.2)) result
  apply no_continuous_boolean_verifier f D hD _ haccept hreject
  apply continuous_register_along Q _ _ (fun _ => continuous_const)
  rintro (b | c)
  · exact continuous_const
  · simpa only [Sum.elim_inr, Matrix.smul_apply, smul_eq_mul, id_eq] using
      (continuous_id.mul_const (D c.1 c.2))

end MatrixComplexity.MatrixProductVerification
