import MatrixComplexityLean.SeedRowPush

/-! # Appending nonlinear equations and equality comparisons -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

variable [RCLike F] {R : Rules F} {U V : Set (I → F)} {P Q : Bank F I}
  {f g : Signal F I} {out : (I → F) → Bill}
variable [Fintype I]
open Straight
local notation "ι" => RingHom.id F
variable {T : Type} [Fintype T] (S : Straight F I T m)

def advance (g : Gate F (Reg I m)) : Gate F (Reg I (m+1)) :=
  ⟨g.op,nextRow g.left,nextRow g.right⟩

variable (g : Gate F (Reg I m))

def more : Straight F I T (m+1) where
  gate := Fin.snoc (fun i => advance (S.gate i)) (advance g)
  test i := nextRow (S.test i)
  prior i j h := by
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · simp [advance,nextRow]
    · simp at h
    · simp [advance,nextRow]
    · simp only [Fin.snoc_castSucc,advance,nextRow,snoc_old]
      exact S.prior _ _ (by simpa using h)

variable (o : Alphabet F) (x : I → F)

def applyGate (g : Gate F (Reg I m)) (o : Alphabet F) (x : Reg I m → F) :=
  g.op.act o (g.left.app ι x) (g.right.app ι x)

theorem more_run : (more S g).run ι o x =
    snoc (S.run ι o x) (applyGate g o (S.run ι o x)) := by
  symm
  apply run_unique
  · rfl
  intro i
  cases i using Fin.lastCases with
  | last => simp [step,more,advance,applyGate]
  | cast j =>
    simp only [snoc_old,step,more,Fin.snoc_castSucc,advance,next_app]
    exact S.out _ _ _ _

theorem more_valid (h : S.valid ι o x)
    (hg : g.op.valid o (g.left.app ι (S.run ι o x)) (g.right.app ι (S.run ι o x))) :
    (more S g).valid ι o x := by
  intro i
  rw [more_run]
  cases i using Fin.lastCases with
  | last => simpa only [good,more,Fin.snoc_last,advance,next_app] using hg
  | cast j => simpa only [good,more,Fin.snoc_castSucc,advance,next_app] using h j

theorem more_res : (more S g).res ι o x = S.res ι o x := by
  rw [res,more_run]
  funext i
  exact next_app _ _ _

variable (Z : Straight F I (Fin n) m) (r : Row F (Reg I m))

def guard : Straight F I (Fin (n+1)) m :=
  ⟨Z.gate,Z.prior,Fin.snoc Z.test r⟩

theorem guard_run : (guard Z r).run ι o x = Z.run ι o x := by
  symm
  exact run_unique _ _ _ _ _ rfl (Z.out _ _ _)

theorem guard_valid :
    (guard Z r).valid ι o x ↔ Z.valid ι o x := by
  simp only [valid,guard_run]; rfl

theorem guard_res : (guard Z r).res ι o x = 0 ↔ Z.res ι o x = 0 ∧ r.app ι (Z.run ι o x) = 0 := by
  simp only [res,guard_run,funext_iff,outputs,Pi.zero_apply]
  constructor
  · intro h
    exact ⟨fun i => by simpa [guard] using h i.castSucc,by simpa [guard] using h (Fin.last n)⟩
  rintro ⟨h,h'⟩ i
  cases i using Fin.lastCases with
  | last => simpa [guard] using h'
  | cast j => simpa [guard] using h j

end Machines

end MatrixComplexity.LimitedRandomness
