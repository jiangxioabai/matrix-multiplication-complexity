import MatrixComplexityLean.SeedHardy

/-! # Affine registers and a finite list of nonlinear gates -/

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

variable [Field F] {σ : F →+* K} {T : Type} [Fintype T] {o : Alphabet K}


structure Row (F X : Type) where
  bias : F
  wt : X → F

namespace Row

def lin (r : Row F X) (σ : F →+* K) : (X → K) →ₗ[K] K := dotDual (σ ∘ r.wt)
def app (r : Row F X) (σ : F →+* K) (x : X → K) := σ r.bias + r.lin σ x

def Fixed (r : Row F X) (σ : F →+* K) (δ : Motion K) :=
  δ (σ r.bias) = 0 ∧ ∀ i, δ (σ (r.wt i)) = 0

theorem Fixed.lin {r : Row F X} {δ : Motion K} (h : r.Fixed σ δ) (x : X → K) :
    δ (r.lin σ x) = r.lin σ (δ.vec x) := by
  change δ (dp _ x) = dp _ _
  rw [δ.dot,show δ.vec (σ ∘ r.wt) = 0 from funext h.2,nil_dp,zero_add]

theorem Fixed.app {r : Row F X} {δ : Motion K} (h : r.Fixed σ δ) (x : X → K) :
    δ (r.app σ x) = r.lin σ (δ.vec x) := by rw [Row.app,δ.add,h.1,zero_add,h.lin]

def vars (r : Row F X) := insert r.bias (Finset.univ.image r.wt)

end Row

inductive Op | mul | div | exp | log
deriving DecidableEq

def Op.act (o : Alphabet K) (a b : K) : Op → K
  | .mul => a*b
  | .div => a/b
  | .exp => o.exponential a
  | .log => o.logarithm a

def Op.valid (o : Alphabet K) (a b : K) : Op → Prop
  | .mul => True
  | .div => b ≠ 0
  | .exp => o.unary
  | .log => o.unary ∧ o.positive a ∧ o.exponential (o.logarithm a) = a ∧ a ≠ 0

structure Gate (F X : Type) where
  op : Op
  left : Row F X
  right : Row F X

abbrev Reg (I : Type) (m : ℕ) := I ⊕ Fin m

/-- A frozen path carries its nonlinear operands after folding the
additive registers into affine forms. A coefficient of a later or equal
register must be zero. Including arbitrary scalar coefficients only
enlarges the model for lower bounds. -/
structure Straight (F I T : Type) (m : ℕ) [Field F] where
  gate : Fin m → Gate F (Reg I m)
  prior : ∀ i j, i ≤ j → (gate i).left.wt (.inr j) = 0 ∧ (gate i).right.wt (.inr j) = 0
  test : T → Row F (Reg I m)

namespace Straight

variable (S : Straight F I T m) (σ : F →+* K) (o : Alphabet K)

def vars : Finset F :=
  (Finset.univ.biUnion fun i => (S.gate i).left.vars ∪ (S.gate i).right.vars) ∪
  (Finset.univ.biUnion fun i => (S.test i).vars)

def step (i : Fin m) (y : Reg I m → K) :=
  (S.gate i).op.act o ((S.gate i).left.app σ y) ((S.gate i).right.app σ y)

def good (i : Fin m) (y : Reg I m → K) :=
  (S.gate i).op.valid o ((S.gate i).left.app σ y) ((S.gate i).right.app σ y)

def outputs (y : Reg I m → K) (i : T) := (S.test i).app σ y

def Inputs (I : Type) (m : ℕ) (K : Type) [Field K] : MapV K (Reg I m) I where
  toFun y i := y (.inl i)
  map_add' a b := rfl
  map_smul' c a := rfl

def R : MapV K (Reg I m) T := LinearMap.pi fun i => (S.test i).lin σ

def Fixed (δ : Motion K) := ∀ a ∈ S.vars, δ (σ a) = 0

theorem fix_row {C : Finset F} {δ : Motion K} {r : Row F X} (hf : ∀ a ∈ C, δ (σ a) = 0)
    (h : r.vars ⊆ C) : r.Fixed σ δ := by
  refine ⟨hf _ (h (by simp [Row.vars])),fun i => hf _ (h ?_)⟩
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

variable {S σ}
theorem Fixed.gates {δ : Motion K} (h : S.Fixed σ δ) (i : Fin m) :
    (S.gate i).left.Fixed σ δ ∧ (S.gate i).right.Fixed σ δ := by
  have e : (S.gate i).left.vars ∪ (S.gate i).right.vars ⊆ S.vars := fun _ ha =>
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,ha⟩)
  exact ⟨fix_row _ h (Finset.subset_union_left.trans e),fix_row _ h (Finset.subset_union_right.trans e)⟩

theorem Fixed.tests {δ : Motion K} (h : S.Fixed σ δ) (i : T) :
    (S.test i).Fixed σ δ := fix_row _ h fun _ ha =>
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,ha⟩)

end Straight

end MatrixComplexity.LimitedRandomness
