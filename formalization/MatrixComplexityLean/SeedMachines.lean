import MatrixComplexityLean.SeedGenericZero

/-! # Scalar trees, exact comparisons and two separate operation counters -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

abbrev Signal (F I : Type) := (I → F) → F
abbrev Bank (F I : Type) := Set (Signal F I)

/-- Strict comparisons are represented by two disjoint open sets.
In the equality-only model the first one is empty. -/
structure Rules (F : Type) [RCLike F] where
  ops : Alphabet F
  free : Bool
  left : Set F
  right : Set F
  lo : IsOpen left
  ro : IsOpen right
  apart : Disjoint left right
  covers : left ∪ right = {0}ᶜ

def equality [RCLike F] (o : Alphabet F) : Rules F :=
  ⟨o,false,∅,{0}ᶜ,isOpen_empty,isClosed_singleton.isOpen_compl,by simp,
    empty_union _⟩

def realRules (free : Bool := false) : Rules ℝ where
  ops := realOps
  free := free
  left := Iio 0
  right := Ioi 0
  lo := isOpen_Iio
  ro := isOpen_Ioi
  apart := Set.disjoint_left.mpr fun x h h' => lt_asymm (show x<0 from h) (show 0<x from h')
  covers := by ext; simp [← ne_iff_lt_or_gt]

def complexRules := equality complexOps

structure Bill where
  accept : Bool
  gates : ℕ
  work : ℕ
  deriving DecidableEq

def start (F I : Type) : Bank F I :=
  {f | (∃ i : I, f = (fun x => x i)) ∨ (∃ c : F, f = (fun _ => c))}

def branch [RCLike F] (U : Set (I → F)) (f g : Signal F I) (H : Set F) :=
  {x ∈ U | f x-g x ∈ H}

variable [RCLike F] {R : Rules F} {U V : Set (I → F)} {P Q : Bank F I}
  {f g : Signal F I} {out : (I → F) → Bill}

/-- Values available to an instruction are functions of the original
input, obtained from previous instructions on this path. Nonlinear cost
includes even a multiplication by a constant. Extra affine instructions
can be enabled for nonlinear lower bounds. -/
inductive Step (R : Rules F) (U : Set (I → F)) (P : Bank F I) : Bank F I → ℕ → ℕ → Prop
  | add {f g : Signal F I} : f ∈ P → g ∈ P → Step R U P (insert (f+g) P) 0 1
  | sub {f g : Signal F I} : f ∈ P → g ∈ P → Step R U P (insert (f-g) P) 0 1
  | scale {f : Signal F I} (c : F) : R.free = true → f ∈ P → Step R U P (insert (c • f) P) 0 0
  | plus {f g : Signal F I} : R.free = true → f ∈ P → g ∈ P → Step R U P (insert (f+g) P) 0 0
  | gate {f g : Signal F I} (op : Op) : f ∈ P → g ∈ P →
      (∀ x ∈ U, op.valid R.ops (f x) (g x)) →
      Step R U P (insert (fun x => op.act R.ops (f x) (g x)) P) 1 1

/-- An inductive derivation is a finite tree. At each comparison all
three subtrees must be supplied, including rejection paths. -/
inductive Tree (R : Rules F) (out : (I → F) → Bill) :
    Set (I → F) → Bank F I → ℕ → ℕ → Prop
  | leaf {U : Set (I → F)} {P : Bank F I} {m n : ℕ} (b : Bool) : (∀ x ∈ U, out x = ⟨b,m,n⟩) → Tree R out U P m n
  | step {U : Set (I → F)} {P Q : Bank F I} {m n a b : ℕ} : Step R U P Q a b → Tree R out U Q (m+a) (n+b) →
      Tree R out U P m n
  | compare {U : Set (I → F)} {P : Bank F I} {m n : ℕ} {f g : Signal F I} : f ∈ P → g ∈ P →
      Tree R out (branch U f g R.left) P m (n+1) →
      Tree R out (branch U f g {0}) P m (n+1) →
      Tree R out (branch U f g R.right) P m (n+1) →
      Tree R out U P m n

def Computes (R : Rules F) (out : (I → F) → Bill) := Tree R out univ (start F I) 0 0

inductive History (R : Rules F) : Set (I → F) → Bank F I → ℕ → ℕ → Prop
  | empty : History R univ (start F I) 0 0
  | step {U : Set (I → F)} {P Q : Bank F I} {m n a b : ℕ} : History R U P m n → Step R U P Q a b →
      History R U Q (m+a) (n+b)
  | test {U : Set (I → F)} {P : Bank F I} {m n : ℕ} {f g : Signal F I} {H : Set F} : History R U P m n → f ∈ P → g ∈ P →
      (H = {0} ∨ H = R.left ∨ H = R.right) → History R (branch U f g H) P m (n+1)

theorem either (R : Rules F) (x : F) : x ∈ R.left ∨ x ∈ ({0}:Set F) ∨ x ∈ R.right := by
  by_cases h : x=0
  · exact Or.inr (Or.inl h)
  have he : x ∈ R.left ∪ R.right := by rw [R.covers]; exact h
  exact he.imp_right Or.inr

end Machines

end MatrixComplexity.LimitedRandomness
