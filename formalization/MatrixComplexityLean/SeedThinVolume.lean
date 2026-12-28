import MatrixComplexityLean.SeedThinPair

/-! # Exact sample counts for the two overlapping interpolation problems -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Thin
open Construction
variable (T : Book k) (B : Book l) (R : Book r)

def normBox : block T ⊕ block B → ℕ :=
  Sum.elim (fun _ => 2*T.radix) (fun _ => 2*B.radix)

def innerBox : block T ⊕ R.Var → ℕ :=
  Sum.elim (fun _ => 2*T.radix) (fun _ => 3*R.radix)

theorem volume_norm : volume (normBox T B) = (T.capacity 2)^2 * (B.capacity 2)^2 := by
  simp [volume,normBox,Fintype.prod_sum_type,Book.capacity,block,Book.Var,sq,pow_add]

theorem volume_inner : volume (innerBox T R) = (T.capacity 2)^2 * R.capacity 3 := by
  simp [volume,innerBox,Fintype.prod_sum_type,Book.capacity,block,Book.Var,sq,pow_add]

theorem norm_degree :
    let x := T.axis (inl (block T) (block B))
    let y := B.axis (inr (block T) (block B))
    (x+y)+(x+y) = normBox T B := by
  dsimp only
  funext i
  cases i with
  | inl i =>
    have he := T.axis_hit (inl (block T) (block B)) i
    have hh := B.axis_away (inr (block T) (block B)) (i:=.inl i) (fun _ => Sum.inl_ne_inr)
    simp only [Pi.add_apply,normBox,Sum.elim_inl]
    change T.axis (inl (block T) (block B)) (.inl i) = _ at he
    omega
  | inr i =>
    have he := B.axis_hit (inr (block T) (block B)) i
    have hh := T.axis_away (inl (block T) (block B)) (i:=.inr i) (fun _ => Sum.inr_ne_inl)
    simp only [Pi.add_apply,normBox,Sum.elim_inr]
    change B.axis (inr (block T) (block B)) (.inr i) = _ at he
    omega

theorem inner_degree :
    let x := T.axis (inl (block T) R.Var)
    let y := R.limit (inr (block T) R.Var)
    (x+x)+(y+y+y) = innerBox T R := by
  dsimp only
  funext i
  cases i with
  | inl i =>
    have he := T.axis_hit (inl (block T) R.Var) i
    have hh := R.away (inr (block T) R.Var) (i:=.inl i) (fun _ => Sum.inl_ne_inr)
    simp only [Pi.add_apply,innerBox,Sum.elim_inl]
    change T.axis (inl (block T) R.Var) (.inl i) = _ at he
    omega
  | inr i =>
    have he := R.at_index (inr (block T) R.Var) i
    have hh := T.axis_away (inl (block T) R.Var) (i:=.inr i) (fun _ => Sum.inr_ne_inl)
    simp only [Pi.add_apply,innerBox,Sum.elim_inr]
    change R.limit (inr (block T) R.Var) (.inr i) = _ at he
    omega

end Thin

end Machines

end MatrixComplexity.LimitedRandomness
