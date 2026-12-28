import MatrixComplexityLean.SeedLinearization

/-! # Total forward evaluation on directions and its regular interpretation -/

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

namespace Straight

variable [Field F] {T : Type} [Fintype T]
variable (S : Straight F I T m) (σ : F →+* K) (o : Alphabet K)

def rate (a b c x y : K) : Op → K
  | .mul => x*b + a*y
  | .div => (x-c*y)/b
  | .exp => c*x
  | .log => x/a

theorem rate_eq {g : Op} {a b : K} (h : g.valid o a b) (c x y : K) :
    g.linear a b c x y (rate a b c x y g) = 0 := by
  cases g with
  | mul => simp [Op.linear,rate]
  | exp => simp [Op.linear,rate]
  | div => rw [Op.linear,rate,div_mul_cancel₀ _ h]; ring
  | log => rw [Op.linear,rate,mul_div_cancel₀ _ h.2.2.2,sub_self]

def update (y : Reg I m → K) (i : Fin m) (z : Reg I m → K) :=
  rate ((S.gate i).left.app σ y) ((S.gate i).right.app σ y) (y (.inr i))
    ((S.gate i).left.lin σ z) ((S.gate i).right.lin σ z) (S.gate i).op

def directions (y : Reg I m → K) (a : I → K) (i : Fin m) : K :=
  S.update σ y i (Sum.elim a (fun j => if h : j < i then directions y a j else 0))
termination_by i

def forward (x a : I → K) := Sum.elim a (S.directions σ (S.run σ o x) a)

theorem forward_out (x a : I → K) (i : Fin m) :
    S.forward σ o x a (.inr i) = S.update σ (S.run σ o x) i (S.forward σ o x a) := by
  change S.directions σ (S.run σ o x) a i = _
  rw [directions]
  let f := Sum.elim a fun j => if h : j < i then S.directions σ (S.run σ o x) a j else 0
  have he : Before i f (S.forward σ o x a) :=
    ⟨fun _ => rfl,fun j hj => by simp [f,forward,hj]⟩
  change S.update σ _ i f = _
  simp only [update,(S.gate_before σ he).1,(S.gate_before σ he).2]

theorem forward_eq {x : I → K} (h : S.valid σ o x) (a : I → K) :
    S.forward σ o x a = (S.system σ o x h).U a := by
  let M := S.system σ o x h
  have he : M.A (S.forward σ o x a) = 0 := by
    funext i
    let y := S.run σ o x
    let z := S.forward σ o x a
    change (S.gate i).op.linear ((S.gate i).left.app σ y) ((S.gate i).right.app σ y)
      (y (.inr i)) ((S.gate i).left.lin σ z) ((S.gate i).right.lin σ z)
        (S.forward σ o x a (.inr i)) = 0
    rw [forward_out]
    exact rate_eq o (h i) _ _ _
  have hu := M.decompose (S.forward σ o x a)
  rw [he,map_zero,add_zero] at hu
  exact hu.symm

def diff (x a : I → K) := S.R σ (S.forward σ o x a)
def force (x : I → K) (i : I) := dp (S.res σ o x) (S.diff σ o x (basisV K i))

theorem force_eq {x : I → K} (h : S.valid σ o x) :
    S.force σ o x = (S.system σ o x h).grad (S.res σ o x) := by
  funext i
  rw [force,diff,S.forward_eq σ o h,← dp_basis ((S.system σ o x h).grad _) i,
    Implicit.grad_spec]
  rfl

end Straight

end MatrixComplexity.LimitedRandomness
