import MatrixComplexityLean.SeedProgram

/-! # First, second and third gate variations in implicit form -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

open Lens
variable {K : Type} [Field K]
variable [Fintype I] [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype X] [Fintype Y]

namespace Op
variable {a b c : K} {δ : Motion K} {o : Alphabet K} {g : Op}

def diag (b c : K) : Op → K
  | .div => b
  | .log => c
  | _ => 1

def linear (a b c : K) (x y z : K) : Op → K
  | .mul => z - (x*b + a*y)
  | .div => z*b + c*y - x
  | .exp => z - c*x
  | .log => a*z - x

def fst (x z : K) : Op → K
  | .mul | .exp => x
  | .div | .log => z

def snd (x y z : K) : Op → K
  | .mul | .div => y
  | .exp => x
  | .log => z

def unary : Op → K
  | .mul | .div => 0
  | .exp | .log => 1

def factor (a c : K) : Op → K
  | .mul => -1
  | .div => 1
  | .exp => -c/2
  | .log => a/2

theorem diagonal (h : g.valid o a b) : g.diag b a ≠ 0 := by
  cases g <;> simp_all [valid,diag]

theorem clear_output (h : g.valid o a b) (z : K)
    (he : g.linear a b c 0 0 z = 0) : z = 0 := by
  apply (mul_eq_zero.mp (show z * g.diag b a = 0 by
    cases g <;> simp_all [diag,linear,mul_comm])).resolve_right (diagonal h)

theorem differential (h : g.valid o a b) (he : c = g.act o a b)
    (hd : Compatible o δ) :
    g.linear a b c (δ a) (δ b) (δ c) = 0 := by
  cases g with
  | mul => rw [he]; simp [linear,act,δ.mul]
  | exp => rw [he]; simp [linear,act,hd a]
  | div =>
    have hm : c*b = a := by rw [he,act,div_mul_cancel₀ _ h]
    rw [linear,← δ.mul,hm,sub_self]
  | log =>
    have hm : o.exponential c = a := by rw [he,act]; exact h.2.2.1
    rw [linear,← hm,← hd c,sub_self]

theorem change [CharZero K] (h : g.linear a b c (δ a) (δ b) (δ c) = 0)
    (x y z : K) :
    δ (g.linear a b c x y z) = g.linear a b c (δ x) (δ y) (δ z) +
      g.factor a c * (g.fst (δ a) (δ c) * g.snd x y z +
        g.snd (δ a) (δ b) (δ c) * g.fst x z) := by
  cases g <;> simp only [linear,Motion.sub,Motion.add,Motion.mul,fst,snd,factor] at *
  · ring
  · ring
  · rw [sub_eq_zero.mp h]; ring
  · rw [← sub_eq_zero.mp h]; ring

theorem factor_change [CharZero K] (h : g.linear a b c (δ a) (δ b) (δ c) = 0) :
    δ (g.factor a c) = g.unary (K:=K) * g.fst (δ a) (δ c) * g.factor a c := by
  have ht : δ 2 = 0 := by simpa [one_add_one_eq_two] using δ.add 1 1
  cases g <;> simp only [linear,unary,fst,factor] at *
  · simp
  · simp
  · rw [δ.quot _ two_ne_zero ht,δ.neg,sub_eq_zero.mp h]; ring
  · rw [δ.quot _ two_ne_zero ht,← sub_eq_zero.mp h]; ring

end Op

end MatrixComplexity.LimitedRandomness
