import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Find

/-!
# A maximal minor and the coefficients of its one-row extensions

The rows can be indexed by an infinite type. A nonzero determinant
requires distinct columns, so the set of possible orders is bounded.
-/

noncomputable section
namespace MatrixComplexity.AttentionPrecision.Hessian.Minors

open Matrix
open scoped BigOperators

variable {U V : Type} [Fintype V] [DecidableEq V] {r A T : ℕ}
  (B : U → V → ℕ) (f : Fin r → U) (g : Fin r → V)

def sub (f : Fin r → U) (g : Fin r → V) : Matrix (Fin r) (Fin r) ℤ :=
  of fun i j => (B (f i) (g j) : ℤ)

def more {X : Type} (a : X) (e : Fin r → X) : Fin (r+1) → X :=
  Fin.cons a e

@[simp] theorem more_zero {X : Type} (a : X) (e : Fin r → X) : more a e 0 = a := rfl
@[simp] theorem more_succ {X : Type} (a : X) (e : Fin r → X) (i : Fin r) :
    more a e i.succ = e i := by simp [more]

def row (k : V) : Fin (r+1) → V → ℤ :=
  more (fun j => if k=j then 1 else 0) (fun a j => B (f a) j)

def edge (j k : V) : Matrix (Fin (r+1)) (Fin (r+1)) ℤ :=
  of fun a b => row B f k a (more j g b)

theorem size (B : U → V → ℕ) (f : Fin r → U) (g : Fin r → V)
    (h : (sub B f g).det ≠ 0) : r ≤ Fintype.card V := by
  have hi : Function.Injective g := by
    intro i j he
    by_contra hn
    exact h (det_zero_of_column_eq hn (fun a => by simp [sub,he]))
  simpa using Fintype.card_le_of_injective g hi

theorem maximal (B : U → V → ℕ) :
    ∃ (r : ℕ) (f : Fin r → U) (g : Fin r → V), (sub B f g).det ≠ 0 ∧
      ∀ i j, (sub B (more i f) (more j g)).det = 0 := by
  classical
  let P : ℕ → Prop := fun n => ∃ (f : Fin n → U) (g : Fin n → V), (sub B f g).det ≠ 0
  let n := Nat.findGreatest P (Fintype.card V)
  have hp : P n := by
    by_cases hn : n = 0
    · rw [hn]
      exact ⟨Fin.elim0,Fin.elim0,by rw [det_fin_zero]; decide⟩
    exact Nat.findGreatest_of_ne_zero rfl hn
  obtain ⟨f,g,h⟩ := hp
  refine ⟨n,f,g,h,fun i j => ?_⟩
  by_contra hh
  exact Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self n)
    (size B _ _ hh) ⟨_,_,hh⟩

theorem height (hA : 1 ≤ A) (hT : 1 ≤ T) (hv : Fintype.card V ≤ A)
    (h : ∀ i j, B i j ≤ T) (j k : V) :
    |(edge B f g j k).det| ≤ (↑(A*T):ℤ)^A := by
  by_cases he : (edge B f g j k).det = 0
  · rw [he,abs_zero]; positivity
  have hin : Function.Injective (more j g) := by
    intro a b hab
    by_contra hn
    exact he (det_zero_of_column_eq hn (fun i => by simp [edge,hab]))
  have hs : r+1 ≤ A := by
    exact le_trans (by simpa using Fintype.card_le_of_injective _ hin : r+1 ≤ Fintype.card V) hv
  have hb : ∀ a b, |edge B f g j k a b| ≤ (T:ℤ) := by
    intro a b
    cases a using Fin.cases with
    | zero =>
      simp only [edge,of_apply,row,more_zero]
      split <;> simp <;> omega
    | succ i =>
      simp only [edge,of_apply,row,more_succ,Int.abs_natCast]
      exact_mod_cast h (f i) (more j g b)
  have hh := Matrix.det_le (abv:=AbsoluteValue.abs) (A:=edge B f g j k) (x:=(T:ℤ)) hb
  rw [Fintype.card_fin,nsmul_eq_mul] at hh
  apply hh.trans
  have hf := (Nat.factorial_le_pow (r+1)).trans (Nat.pow_le_pow_left hs (r+1))
  have hmul : 1 ≤ A*T := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact_mod_cast (Nat.mul_le_mul_right (T^(r+1)) hf).trans
    ((mul_pow A T (r+1)).symm.le.trans (Nat.pow_le_pow_right hmul hs))

end MatrixComplexity.AttentionPrecision.Hessian.Minors
