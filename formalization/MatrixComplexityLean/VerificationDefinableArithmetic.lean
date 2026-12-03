import MatrixComplexityLean.VerificationGateRegularity
import Mathlib.ModelTheory.Definability
import Mathlib.Tactic.FinCases

/-!
# Definability of arithmetic path evaluations

The parameters contain the real constants of a fixed path. First-order definability of
addition, subtraction, and multiplication gives definability of division. In the extended
model, definability of exponential also gives definability of Lean's real logarithm.
-/

namespace MatrixComplexity.MatrixProductVerification.AnalyticRank

open FirstOrder Set

variable {L : Language} [L.Structure ℝ] {A : Set ℝ}

/-- Algebraic operations needed by the arithmetic model, interpreted on the real numbers. -/
structure DefinableFieldOperations (L : Language) [L.Structure ℝ] (A : Set ℝ) : Prop where
  zero_mem : 0 ∈ A
  add : A.DefinableFun L (fun z : Fin 2 → ℝ => z 0 + z 1)
  sub : A.DefinableFun L (fun z : Fin 2 → ℝ => z 0 - z 1)
  mul : A.DefinableFun L (fun z : Fin 2 → ℝ => z 0 * z 1)

private theorem definable_unary_comp {γ : Type*} {f : ℝ → ℝ} {g : (γ → ℝ) → ℝ}
    (hf : A.DefinableFun L (fun z : Fin 1 → ℝ => f (z 0))) (hg : A.DefinableFun L g) :
    A.DefinableFun L (fun z => f (g z)) :=
  hf.comp (g := fun z => ![g z]) (by
    intro i
    fin_cases i
    exact hg)

/-- Apply a definable binary operation to two definable functions. -/
theorem definable_binary_comp {γ : Type*} {f : ℝ → ℝ → ℝ}
    {g h : (γ → ℝ) → ℝ} (hf : A.DefinableFun L (fun z : Fin 2 → ℝ => f (z 0) (z 1)))
    (hg : A.DefinableFun L g) (hh : A.DefinableFun L h) :
    A.DefinableFun L (fun z => f (g z) (h z)) :=
  hf.comp (g := fun z => ![g z, h z]) (by
    intro i
    fin_cases i
    · exact hg
    · exact hh)

/-- For a nonzero denominator the quotient is the unique product witness. Lean's totalized
division gives the zero value when the denominator is zero. -/
theorem DefinableFieldOperations.div (F : DefinableFieldOperations L A) :
    A.DefinableFun L (fun z : Fin 2 → ℝ => z 0 / z 1) := by
  let Z : Set (Option (Fin 2) → ℝ) := {p | p (some 1) = 0}
  let O : Set (Option (Fin 2) → ℝ) := {p | p none = 0}
  let M : Set (Option (Fin 2) → ℝ) := {p | p none * p (some 1) = p (some 0)}
  have hZ : A.Definable L Z := (DefinableFun.proj L).ofPred_eq_const F.zero_mem
  have hO : A.Definable L O := (DefinableFun.proj L).ofPred_eq_const F.zero_mem
  have hmul : A.DefinableFun L (fun p : Option (Fin 2) → ℝ => p none * p (some 1)) :=
    definable_binary_comp F.mul (DefinableFun.proj L) (DefinableFun.proj L)
  have hM : A.Definable L M := hmul.ofPred_eq (DefinableFun.proj L)
  change A.Definable L {p : Option (Fin 2) → ℝ | p (some 0) / p (some 1) = p none}
  convert (hZ.inter hO).union (hZ.compl.inter hM) using 1
  ext p
  by_cases hp : p (some 1) = 0
  · simp [Z, O, M, hp, eq_comm]
  · simpa [Z, O, M, hp] using (div_eq_iff_mul_eq hp :
      p (some 0) / p (some 1) = p none ↔ p none * p (some 1) = p (some 0))

/-- The graph of the real logarithm is definable from exponential and subtraction.
Positive arguments satisfy the usual inverse relationship. For negative arguments Lean's
real logarithm uses the absolute value, and its value at zero is zero. -/
theorem DefinableFieldOperations.log (F : DefinableFieldOperations L A)
    (hexp : A.DefinableFun L (fun z : Fin 1 → ℝ => Real.exp (z 0))) :
    A.DefinableFun L (fun z : Fin 1 → ℝ => Real.log (z 0)) := by
  let Z : Set (Option (Fin 1) → ℝ) := {p | p (some 0) = 0}
  let O : Set (Option (Fin 1) → ℝ) := {p | p none = 0}
  let E : Set (Option (Fin 1) → ℝ) := {p | Real.exp (p none) = p (some 0)}
  let N : Set (Option (Fin 1) → ℝ) := {p | Real.exp (p none) = 0 - p (some 0)}
  have hZ : A.Definable L Z := (DefinableFun.proj L).ofPred_eq_const F.zero_mem
  have hO : A.Definable L O := (DefinableFun.proj L).ofPred_eq_const F.zero_mem
  have hExpOut : A.DefinableFun L (fun p : Option (Fin 1) → ℝ => Real.exp (p none)) :=
    definable_unary_comp hexp (DefinableFun.proj L)
  have hNegIn : A.DefinableFun L (fun p : Option (Fin 1) → ℝ => 0 - p (some 0)) :=
    definable_binary_comp F.sub (L.definableFun_const _ F.zero_mem) (DefinableFun.proj L)
  have hE : A.Definable L E := hExpOut.ofPred_eq (DefinableFun.proj L)
  have hN : A.Definable L N := hExpOut.ofPred_eq hNegIn
  change A.Definable L {p : Option (Fin 1) → ℝ | Real.log (p (some 0)) = p none}
  convert (hZ.inter hO).union (hE.union hN) using 1
  ext p
  change Real.log (p (some 0)) = p none ↔
    (p (some 0) = 0 ∧ p none = 0) ∨
      (Real.exp (p none) = p (some 0) ∨ Real.exp (p none) = 0 - p (some 0))
  rw [zero_sub]
  constructor
  · intro he
    rcases lt_trichotomy (p (some 0)) 0 with hn | hz | hp
    · exact Or.inr (Or.inr (by rw [← he, Real.exp_log_of_neg hn]))
    · exact Or.inl ⟨hz, by simpa [hz] using he.symm⟩
    · exact Or.inr (Or.inl (by rw [← he, Real.exp_log hp]))
  · rintro (⟨hz, ho⟩ | hp | hn)
    · simp [hz, ho]
    · rw [← hp, Real.log_exp]
    · calc
        Real.log (p (some 0)) = Real.log (-p (some 0)) := (Real.log_neg_eq_log _).symm
        _ = p none := by rw [← hn, Real.log_exp]

variable {X Γ : Type*}

/-- A path's constants are parameters, its unary gates belong to the permitted set, and
its nonlinear binary gates are multiplication and division. The arithmetic model takes
the permitted unary set to be empty. -/
def Program.UsesPrimitives (A : Set ℝ) (U : Set Unary) {n : ℕ} : Program X n → Prop
  | .empty => True
  | .push prev gate => prev.UsesPrimitives A U ∧ match gate with
    | .constant a => a ∈ A
    | .unary op _ => op ∈ U
    | .binary op _ _ => op = Binary.mul ∨ op = Binary.div
    | _ => True

/-- A realized standard path uses the stated operations. When real parameters are allowed,
every real gate constant is available. -/
theorem Program.usesPrimitives_univ_of_standardRegularAt {n : ℕ} (P : Program X n)
    (base : X → ℝ) (hP : P.StandardRegularAt base) :
    P.UsesPrimitives univ {Unary.exp, Unary.log} := by
  induction P with
  | empty => trivial
  | push prev gate ih =>
    refine ⟨ih hP.1, ?_⟩
    cases gate with
    | constant _ => exact mem_univ _
    | input _ => trivial
    | add _ _ => trivial
    | sub _ _ => trivial
    | unary op a =>
      have hop : op = Unary.exp ∨ (op = Unary.log ∧ 0 < prev.eval base a) := hP.2
      exact mem_insert_iff.mpr (hop.imp id (fun h => mem_singleton_iff.mpr h.1))
    | binary op a b =>
      have hop : op = Binary.mul ∨ (op = Binary.div ∧ prev.eval base b ≠ 0) := hP.2
      exact hop.imp id And.left

/-- Each register of a fixed path is definable as a function of the input coordinates.
The permitted unary operations may be absent or supplied as definable primitives. -/
theorem Program.definable_eval {n : ℕ} (P : Program X n) (F : DefinableFieldOperations L A)
    (U : Set Unary) (hU : ∀ op ∈ U, A.DefinableFun L (fun z : Fin 1 → ℝ => op.value (z 0)))
    (input : (Γ → ℝ) → X → ℝ) (hinput : A.DefinableMap L input)
    (hP : P.UsesPrimitives A U) (g : Fin n) :
    A.DefinableFun L (fun z => P.eval (input z) g) := by
  induction P with
  | empty => exact Fin.elim0 g
  | push prev gate ih =>
    have hprev := ih hP.1
    refine Fin.cases ?_ hprev g
    cases gate with
    | constant a => exact L.definableFun_const _ hP.2
    | input x => exact hinput x
    | add a b => exact definable_binary_comp F.add (hprev a) (hprev b)
    | sub a b => exact definable_binary_comp (f := (· - ·)) F.sub (hprev a) (hprev b)
    | unary op a => exact definable_unary_comp (hU op hP.2) (hprev a)
    | binary op a b =>
      rcases (show op = Binary.mul ∨ op = Binary.div from hP.2) with rfl | rfl
      · exact definable_binary_comp F.mul (hprev a) (hprev b)
      · exact definable_binary_comp (f := (· / ·)) F.div (hprev a) (hprev b)

/-- In the extended model one exponential primitive supplies both permitted unary gates. -/
theorem Program.definable_eval_with_exp {n : ℕ} (P : Program X n)
    (F : DefinableFieldOperations L A)
    (hexp : A.DefinableFun L (fun z : Fin 1 → ℝ => Real.exp (z 0)))
    (input : (Γ → ℝ) → X → ℝ) (hinput : A.DefinableMap L input)
    (hP : P.UsesPrimitives A {Unary.exp, Unary.log}) (g : Fin n) :
    A.DefinableFun L (fun z => P.eval (input z) g) := by
  refine P.definable_eval F _ ?_ input hinput hP g
  intro op hop
  simp only [mem_insert_iff, mem_singleton_iff] at hop
  rcases hop with rfl | rfl
  · exact hexp
  · exact F.log hexp

/-- Finite summation of the squared comparison residuals preserves definability, as does
division by two. Use the equality tests of the fixed accepting path for `tests`. -/
theorem Program.definable_equalityPotential {n : ℕ} (P : Program X n)
    (F : DefinableFieldOperations L A) (htwo : 2 ∈ A) (tests : List (Fin n × Fin n))
    (input : (Γ → ℝ) → X → ℝ) (hvalue : ∀ g, A.DefinableFun L (fun z => P.eval (input z) g)) :
    A.DefinableFun L (fun z => P.equalityPotential tests (input z)) := by
  have hsum (terms : List (Fin n × Fin n)) : A.DefinableFun L (fun z =>
      (terms.map fun e => (P.eval (input z) e.1 - P.eval (input z) e.2) ^ 2).sum) := by
    induction terms with
    | nil => exact L.definableFun_const _ F.zero_mem
    | cons e terms ih =>
      have hresidual := definable_binary_comp F.sub (hvalue e.1) (hvalue e.2)
      have hsquare := definable_binary_comp F.mul hresidual hresidual
      simpa only [List.map_cons, List.sum_cons, pow_two] using
        definable_binary_comp F.add hsquare ih
  exact definable_binary_comp F.div (hsum tests) (L.definableFun_const _ htwo)

end MatrixComplexity.MatrixProductVerification.AnalyticRank
