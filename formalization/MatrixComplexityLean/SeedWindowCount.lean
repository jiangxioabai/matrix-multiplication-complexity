import MatrixComplexityLean.SeedWindowCompile

/-! # Charging the same nonlinear budget in a real tree and its holomorphic certificate -/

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

theorem fill (h : Prep R (start F I) P m n) (k : ℕ) :
    ∃ B, Prep R (start F I) B (m+k) (n+k) ∧ P ⊆ B := by
  induction k with
  | zero => exact ⟨_,h,Subset.rfl⟩
  | succ k ih =>
    obtain ⟨B,hB,hs⟩ := ih
    have hc := hB.sub (Can.initial 1)
    exact ⟨_,hB.step (.gate .mul hc hc (fun _ _ => trivial)),hs.trans (subset_insert _ _)⟩

theorem counted [Fintype J] (f g : J → Signal F I)
    (h : Can R (start F I) m n (pairBank f g)) :
    ∃ out, Computes R out ∧ ∀ x, ((out x).accept=true ↔ ∀ j, f j x = g j x) ∧
      (out x).gates=m ∧ (out x).work ≤ n+m+size J := by
  obtain ⟨B,a,b,ha,hb,hp,hs⟩ := h
  obtain ⟨C,hC,hc⟩ := fill hp (m-a)
  rw [Nat.add_sub_of_le ha] at hC
  let out (x : I → F) : Bill := ⟨decide (∀ j, f j x=g j x),m,b+(m-a)+size J⟩
  refine ⟨out,?_,fun x => ⟨by simp [out],rfl,by dsimp [out]; omega⟩⟩
  apply hC.emit
  exact compareList f g Finset.univ (fun i => hc (hs (Or.inl ⟨i,rfl⟩)))
    (fun i => hc (hs (Or.inr ⟨i,rfl⟩))) True (fun x _ => by simp [out,size])

end Continuation

end Machines

end MatrixComplexity.LimitedRandomness
