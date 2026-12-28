import MatrixComplexityLean.SeedFast
import MatrixComplexityLean.SeedFreeze

/-! # A straight preparation gives simultaneous local equality coordinates -/

noncomputable section
namespace MatrixComplexity.LimitedRandomness

open Set Filter CircuitWork MatrixProductVerification MatrixProductVerification.AnalyticRank
  MatrixProductVerification.ReverseCompiler BilinearAlgorithms AsymptoticCosts DeltaRule
open scoped BigOperators Matrix Topology Classical

variable {I J L A B C X Y Z P D Q F G : Type} {p d q n m k l r s a b c u v w j : ℕ}
  {α β γ δ ε κ x y z : ℝ}

namespace Machines

open Lens MeasureTheory

namespace Continuation
open Construction
variable [RCLike F] {R : Rules F} {P Q : Bank F I}
local notation "ι" => RingHom.id F

theorem compile [Fintype I] (h : Prep R (start F I) P m n) :
    ∃ S : Straight F I (Fin 0) m, Frame R.ops S univ P := by
  induction h with
  | done => exact ⟨_,begin_frame _⟩
  | step _ g ih =>
    obtain ⟨S,hS⟩ := ih
    exact hS.step g

theorem equations [Fintype I] [Fintype J] (x y : J → Signal F I)
    (h : Can R (start F I) m n (pairBank x y)) :
    ∃ a ≤ m, ∃ S : Straight F I (Fin (size J)) a,
      (∀ z, S.valid ι R.ops z) ∧ ∀ z i,
        S.res ι R.ops z i = x ((Fintype.equivFin J).symm i) z - y ((Fintype.equivFin J).symm i) z := by
  obtain ⟨P,a,b,ha,_,hp,hs⟩ := h
  obtain ⟨S,hS⟩ := compile hp
  choose t ht using fun i => (hS.regs _ (hs (Or.inl (mem_range_self (f:=x) i)))).sub
    (hS.regs _ (hs (Or.inr (mem_range_self (f:=y) i))))
  let Z : Straight F I (Fin (size J)) a :=
    ⟨S.gate,S.prior,fun i => t ((Fintype.equivFin J).symm i)⟩
  have he (z) : Z.run ι R.ops z = S.run ι R.ops z := by
    have hh (i) : Z.regs ι R.ops z i = S.regs ι R.ops z i := by
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        rw [Straight.regs,Straight.regs]
        have hl : (fun j => if _ : j < i then Z.regs ι R.ops z j else 0) =
            (fun j => if _ : j < i then S.regs ι R.ops z j else 0) := by
          funext j
          split <;> first | exact ih j ‹_› | rfl
        rw [hl]
        rfl
    simp only [Straight.run,funext hh]
  refine ⟨a,ha,Z,fun z i => ?_,fun z i => ?_⟩
  · rw [he]
    exact hS.valid z (mem_univ _) i
  rw [Straight.res,he]
  exact ht _ _

end Continuation

end Machines

end MatrixComplexity.LimitedRandomness
