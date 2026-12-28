import MatrixComplexityLean.SeedGeneric

/-! # A finite language for selecting real and complex solutions -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c h u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

structure Alphabet (F : Type) where
  exponential : F → F
  logarithm : F → F
  unary : Prop
  positive : F → Prop

def realOps : Alphabet ℝ := ⟨Real.exp,Real.log,True,fun x => 0 < x⟩
def complexOps : Alphabet ℂ := ⟨fun _ => 0,fun _ => 0,False,fun _ => False⟩

abbrev Sample (F I : Type) := ℝ × (I → F)

/-- Total functions only. Regularity and the domain of a partial operation
are imposed where a trace is used. -/
inductive Expr [RCLike F] (o : Alphabet F) : (Sample F I → F) → Prop
  | time : Expr o (fun v => ↑v.1)
  | var (i : I) : Expr o (fun v => v.2 i)
  | const (c : F) : Expr o (fun _ => c)
  | add {f g : Sample F I → F} : Expr o f → Expr o g → Expr o (fun x => f x + g x)
  | neg {f} : Expr o f → Expr o (fun x => -f x)
  | mul {f g : Sample F I → F} : Expr o f → Expr o g → Expr o (fun x => f x * g x)
  | inv {f} : Expr o f → Expr o (fun x => (f x)⁻¹)
  | exp {f} : Expr o f → Expr o (fun x => o.exponential (f x))
  | log {f} : Expr o f → Expr o (fun x => o.logarithm (f x))
  | normSq {f} : Expr o f → Expr o (fun x => ↑(‖f x‖^2))

variable [RCLike F] {o : Alphabet F} {f g : (ℝ × (I → F)) → F}


def ExprVec (o : Alphabet F) (f : Sample F I → J → F) := ∀ j, Expr o (fun x => f x j)

theorem Expr.sub (hf : Expr o f) (hg : Expr o g) : Expr o (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Expr.div (hf : Expr o f) (hg : Expr o g) : Expr o (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem Expr.sum {b : J → Sample F I → F} (s : Finset J) (h : ∀ j, Expr o (b j)) :
    Expr o (fun x => ∑ j ∈ s, b j x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Expr.const (I:=I) (o:=o) (0:F))
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem Expr.dot [Fintype J] {a b : Sample F I → J → F}
    (ha : ExprVec o a) (hb : ExprVec o b) :
    Expr o (fun x => Lens.dp (a x) (b x)) :=
  Expr.sum _ fun i => (ha i).mul (hb i)

inductive Test (o : Alphabet F) : (Sample F I → Prop) → Prop
  | eq {f g : Sample F I → F} : Expr o f → Expr o g → Test o (fun x => f x = g x)
  | le {f g : Sample F I → F} : Expr o f → Expr o g → Test o (fun x => RCLike.re (f x) ≤ RCLike.re (g x))
  | both {P Q : Sample F I → Prop} : Test o P → Test o Q → Test o (fun x => P x ∧ Q x)
  | compl {P : Sample F I → Prop} : Test o P → Test o (fun x => ¬ P x)
  | all {J : Type} [Finite J] {P : J → Sample F I → Prop} :
      (∀ j, Test o (P j)) → Test o (fun x => ∀ j, P j x)

theorem Test.either {P Q : Sample F I → Prop} (h : Test o P) (g : Test o Q) :
    Test o (fun x => P x ∨ Q x) := by
  simpa only [not_and_or,not_not] using (h.compl.both g.compl).compl

theorem Test.vec [Finite J] {a b : Sample F I → J → F}
    (ha : ExprVec o a) (hb : ExprVec o b) : Test o (fun x => a x = b x) := by
  simp_rw [funext_iff]
  exact Test.all fun i => Test.eq (ha i) (hb i)

end MatrixComplexity.LimitedRandomness
